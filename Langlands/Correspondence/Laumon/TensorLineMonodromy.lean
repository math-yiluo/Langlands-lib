import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.FourierRankComparisons
import Langlands.Correspondence.Laumon.FieldMonodromyTwist
import Langlands.Correspondence.Laumon.InfinityEndLisseProof
import WeilConjectures.SixFunctors.ProEtale.Adic.AdicProjectionFormula
import WeilConjectures.CategoryTheory.ModuleObjects.RelativeTensorCoequalizer
import WeilConjectures.SixFunctors.ProEtale.Adic.AdicUpperStarKFlat
import WeilConjectures.SixFunctors.ProEtale.Adic.IrreducibleLisseQuotients
import Langlands.Correspondence.Laumon.UnramifiedCompletionSwan
import Langlands.Correspondence.Laumon.LocalTermsSwan
import Langlands.Correspondence.Laumon.LocalTermsBounds
import Langlands.Correspondence.Laumon.SlopeInvariance
import Langlands.Correspondence.Laumon.BoundaryMonodromyRestriction
import Langlands.Weil.Representation.Determinant
import Langlands.Sheaf.LisseTensorStalk

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.FiniteRepresentation

section Restrict

variable {E G H : Type*} [Field E] [Monoid G] [Monoid H]

/-- Restricting a tensor product of representations is the tensor product of the
restrictions. -/
def restrictTprodEquiv (φ : H →* G) (A B : FiniteRepresentation E G) :
    Equiv (restrict φ (of (A.representation.tprod B.representation)))
      (of ((restrict φ A).representation.tprod (restrict φ B).representation)) :=
  Representation.Equiv.mk (LinearEquiv.refl _ _) fun _ => rfl

end Restrict

section Line

universe uE uG uV uW

variable {E : Type uE} [Field E] {G : Type uG} [Group G]

/-- A representation of rank one acts by its determinant character. -/
theorem representation_apply_eq_determinantCharacter_smul
    (B : FiniteRepresentation.{uE, uG, uW} E G) (hB : B.rank = 1) (g : G) (v : B) :
    B.representation g v = (determinantCharacter B g : E) • v := by
  obtain ⟨c, hc, -⟩ :=
    LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one (R := E) hB (B.representation g)
  rw [determinantCharacter_apply, hc, LinearMap.det_smul, LinearMap.det_id, mul_one,
    show Module.finrank E B = 1 from hB, pow_one]
  rfl

/-- The tensor product with a representation of rank one on which `G` acts by the character `χ`
is the twist by `χ`. -/
def tprodLineEquiv (A : FiniteRepresentation.{uE, uG, uV} E G)
    (B : FiniteRepresentation.{uE, uG, uW} E G) (χ : G →* Eˣ) (hB : B.rank = 1)
    (hχ : ∀ g v, B.representation g v = (χ g : E) • v) :
    Equiv (of (A.representation.tprod B.representation)) (twist χ A) := by
  let b : B ≃ₗ[E] E := LinearEquiv.ofFinrankEq B E (hB.trans (Module.finrank_self E).symm)
  let t : TensorProduct E A B ≃ₗ[E] A :=
    (TensorProduct.congr (LinearEquiv.refl E A) b).trans (TensorProduct.rid E A)
  refine Representation.Equiv.mk t fun g => ?_
  apply TensorProduct.ext'
  intro a v
  change b (B.representation g v) • A.representation g a =
    (χ g : E) • A.representation g (b v • a)
  rw [hχ g v, map_smul, smul_eq_mul, mul_smul, map_smul]

end Line

end Langlands.FiniteRepresentation

namespace Langlands.Henniart.Laumon

section Field

variable (ℓ : ℕ) [Fact ℓ.Prime] {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω]
  [IsSepClosure K Ω]

/-- The monodromy of the tensor product of two lisse sheaves on `Spec K` is the tensor product
of their monodromies: the comparison of stalks `fieldTensorStalkMap` is a bijective
intertwiner. -/
def fieldMonodromyTensorEquiv (G H : ProEtale.LisseSheaf ℓ (Spec (.of K))) :
    FiniteRepresentation.Equiv
      (FiniteRepresentation.of ((fieldMonodromyRepresentation ℓ K Ω G).representation.tprod
        (fieldMonodromyRepresentation ℓ K Ω H).representation))
      (fieldMonodromyRepresentation ℓ K Ω (fieldLisseTensor ℓ G H)) :=
  Representation.Equiv.mk
    (LinearEquiv.ofBijective (fieldTensorStalkMap (Ω := Ω) ℓ G H)
      (fieldTensorStalkMap_bijective (Ω := Ω) ℓ G H))
    fun σ => LinearMap.ext fun x => (fieldTensorStalkMap_fieldMonodromy ℓ G H σ x).symm

/-- A lisse sheaf on `Spec K` whose underlying sheaf is isomorphic to the monoidal tensor product
`G ⊗ H` of two lisse sheaves is isomorphic to their lisse tensor product. -/
def lisseIsoFieldLisseTensor {T G H : ProEtale.LisseSheaf ℓ (Spec (.of K))}
    (e : T.obj ≅ G.obj ⊗ H.obj) : T ≅ fieldLisseTensor ℓ G H :=
  ObjectProperty.isoMk _ (e ≪≫ (((ordinaryTensorBifunctorIso ℓ _).app H.obj).app G.obj).symm)

/-- A lisse sheaf on `Spec K` whose underlying sheaf is isomorphic to `G ⊗ H` has monodromy
equivalent to the tensor product of the monodromies of `G` and `H`. -/
def fieldMonodromyEquivTprodOfIso {T G H : ProEtale.LisseSheaf ℓ (Spec (.of K))}
    (e : T.obj ≅ G.obj ⊗ H.obj) :
    FiniteRepresentation.Equiv (fieldMonodromyRepresentation ℓ K Ω T)
      (FiniteRepresentation.of ((fieldMonodromyRepresentation ℓ K Ω G).representation.tprod
        (fieldMonodromyRepresentation ℓ K Ω H).representation)) :=
  (FiniteRepresentation.equivOfIso
    ((fieldMonodromyFunctor ℓ K Ω).mapIso (lisseIsoFieldLisseTensor ℓ e))).trans
    (fieldMonodromyTensorEquiv ℓ G H).symm

end Field

section Infinity

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

/-- The local monodromy at `∞` of `𝓗ⁿK` is the restriction of the monodromy of the lisse
pullback of `𝓗ⁿK` to the punctured henselian trait at `∞`. -/
theorem infinityMonodromy_eq_restrict
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧) (n : ℤ) :
    infinityMonodromy k ℓ K n =
      (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k)
        ⟨_, infinityEndLisse k ℓ K n⟩).restrict (completionRestriction k) := by
  rw [infinityMonodromy, dite_eq_left (infinityEndLisse k ℓ K n)]

/-- If the `n`-th cohomology sheaf of `K'` is isomorphic to the tensor product of the `n`-th
cohomology sheaf of `K` with the `0`-th cohomology sheaf of `L`, then the local monodromy at `∞`
of `𝓗ⁿK'` is equivalent to the tensor product of those of `𝓗ⁿK` and `𝓗⁰L`. -/
theorem infinityMonodromy_equiv_tprod_of_iso
    (K K' L : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧) (n : ℤ)
    (e : curveCohomologySheaf ℓ (fourierLine k).left K' n ≅
      curveCohomologySheaf ℓ (fourierLine k).left K n ⊗
        curveCohomologySheaf ℓ (fourierLine k).left L 0) :
    Nonempty (FiniteRepresentation.Equiv (infinityMonodromy k ℓ K' n)
      (FiniteRepresentation.of ((infinityMonodromy k ℓ K n).representation.tprod
        (infinityMonodromy k ℓ L 0).representation))) := by
  rw [infinityMonodromy_eq_restrict, infinityMonodromy_eq_restrict,
    infinityMonodromy_eq_restrict]
  have hK' := infinityEndLisse k ℓ K' n
  have hK := infinityEndLisse k ℓ K n
  have hL := infinityEndLisse k ℓ L 0
  let := adicUpperStarMonoidalOfCondensed (l := ℓ) (puncturedEndToLine k .infinity)
  let e' : infinityEndSheaf k ℓ K' n ≅ infinityEndSheaf k ℓ K n ⊗ infinityEndSheaf k ℓ L 0 :=
    ((puncturedEndToLine k .infinity)^*ᵃ[ℓ]).mapIso e ≪≫ (Functor.Monoidal.μIso _ _ _).symm
  let f := fieldMonodromyEquivTprodOfIso (Ω := endGenericClosure k) ℓ
    (T := ⟨_, hK'⟩) (G := ⟨_, hK⟩) (H := ⟨_, hL⟩) e'
  let g := FiniteRepresentation.restrictTprodEquiv (completionRestriction k)
      (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) ⟨_, hK⟩)
      (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) ⟨_, hL⟩)
  exact ⟨(FiniteRepresentation.restrictEquiv (completionRestriction k) f).trans g⟩

end Infinity

open Langlands.Ramification.Local (localWildInertia)

section Swan

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  {H : Type*} [Group H] (f : H →* (Ω ≃ₐ[K] Ω)) {ℓ : ℕ} [Fact ℓ.Prime]

/-- Tensoring with a representation of rank one on which wild inertia acts trivially does not
change Laumon's Swan conductor `s(V)`. -/
theorem ladicSwan_tprod_line (A : FiniteRepresentation.{0, _, _} (PadicAlgCl ℓ) H)
    (B : FiniteRepresentation.{0, _, _} (PadicAlgCl ℓ) H) (hB : B.rank = 1)
    (hwild : ∀ h : H, f h ∈ localWildInertia K Ω → B.representation h = 1) :
    ladicSwan f (FiniteRepresentation.of (A.representation.tprod B.representation)) =
      ladicSwan f A := by
  let χ := FiniteRepresentation.determinantCharacter B
  have hχ := FiniteRepresentation.representation_apply_eq_determinantCharacter_smul B hB
  rw [ladicSwan_eq_of_equiv f (FiniteRepresentation.tprodLineEquiv A B χ hB hχ)]
  refine ladicSwan_twist f A χ fun h hh => Units.ext ?_
  rw [Units.val_one]
  change LinearMap.det (B.representation h) = 1
  rw [hwild h hh, map_one]

end Swan

section Completion

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

variable {C : Scheme.{u}} [IsIntegral C] {W : C.Opens} [Nonempty W]
  {Q : Ideal (integralClosure Γ(C, W) (SeparableClosure C.functionField))}

/-- Tensoring a lisse sheaf with a lisse line whose local monodromy at the place `Q` is
unramified does not change the Swan conductor at `Q`. -/
theorem completionSwan_eq_of_iso_tensor_line (U : C.Opens) [Nonempty U] (ℓ : ℕ) [Fact ℓ.Prime]
    {F G H : ProEtale.LisseSheaf ℓ U} (e : G.obj ≅ F.obj ⊗ H.obj)
    (hrank : (boundaryMonodromy C U ℓ W H Q).rank = 1)
    (hH : ∀ g : Gal(SeparableClosure C.functionField/placeDecompositionField C W Q),
      AlgEquiv.restrictScalarsHom C.functionField g ∈
          Q.inertia Gal(SeparableClosure C.functionField/C.functionField) →
        (boundaryMonodromy C U ℓ W H Q).representation g = 1)
    (D : PlaceCompletionDatum C W Q) :
    completionSwan U ℓ G D = completionSwan U ℓ F D := by
  unfold completionSwan
  let := adicUpperStarMonoidalOfCondensed (l := ℓ) (henselianPoint C U W Q)
  let e' : (henselianPoint C U W Q)^*ᵃ[ℓ].obj G.obj ≅
      (henselianPoint C U W Q)^*ᵃ[ℓ].obj F.obj ⊗ (henselianPoint C U W Q)^*ᵃ[ℓ].obj H.obj :=
    ((henselianPoint C U W Q)^*ᵃ[ℓ]).mapIso e ≪≫ (Functor.Monoidal.μIso _ _ _).symm
  refine (ladicSwan_eq_of_equiv (A := boundaryMonodromy C U ℓ W G Q) _
    (fieldMonodromyEquivTprodOfIso (Ω := SeparableClosure C.functionField) ℓ
      (T := G.upperStar ℓ (henselianPoint C U W Q)) (G := F.upperStar ℓ (henselianPoint C U W Q))
      (H := H.upperStar ℓ (henselianPoint C U W Q)) e')).trans ?_
  refine ladicSwan_tprod_line _ (boundaryMonodromy C U ℓ W F Q) (boundaryMonodromy C U ℓ W H Q)
    hrank fun g hg => hH g ?_
  have hI := D.restrictScalars_mem_inertia (localWildInertia_le_absoluteInertia _ _ hg)
  rwa [show D.φ (D.φ.symm.toMulEquiv.toMonoidHom g) = g from D.φ.apply_symm_apply g] at hI

end Completion

section Sheaf

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

variable (ℓ : ℕ) [Fact ℓ.Prime]

set_option synthInstance.maxHeartbeats 400000 in
/-- On a smooth curve `C` over a finite field `k` with `ℓ` invertible in `k`, tensoring an
`ℓ`-adic sheaf `F` that is lisse on a dense open with a lisse sheaf `𝓛` of rank one on `C` does
not change the Swan conductor at a closed point. -/
theorem sheafSwan_eq_of_iso_tensor_line (k : Type u) [Field k] [Finite k] (hℓ : (ℓ : k) ≠ 0)
    (C : Scheme.{u}) [IsIntegral C] [C.Over (Spec (.of k))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
    {F G 𝓛 : ProEtale.AdicSheaf ℓ C} (e : G ≅ F ⊗ 𝓛) (h𝓛 : IsAdicLisseSheaf 𝓛)
    (hrank : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ C),
      Module.finrank (PadicAlgCl ℓ)
        ((WeilCoefficients.toModuleCat ℓ).obj ((geometricStalkFunctor ℓ s).obj 𝓛)) = 1)
    (U : C.Opens) [Nonempty U] (hU : IsAdicLisseSheaf ((U.ι)^*ᵃ[ℓ].obj F))
    (z : C) (hz : IsClosed ({z} : Set C)) :
    sheafSwan C ℓ G z = sheafSwan C ℓ F z := by
  let := adicUpperStarMonoidalOfCondensed (l := ℓ) U.ι
  let eU : (U.ι)^*ᵃ[ℓ].obj G ≅ (U.ι)^*ᵃ[ℓ].obj F ⊗ (U.ι)^*ᵃ[ℓ].obj 𝓛 :=
    ((U.ι)^*ᵃ[ℓ]).mapIso e ≪≫ (Functor.Monoidal.μIso _ _ _).symm
  have h𝓛U : IsAdicLisseSheaf ((U.ι)^*ᵃ[ℓ].obj 𝓛) := h𝓛.upperStar U.ι
  have hGU : IsAdicLisseSheaf ((U.ι)^*ᵃ[ℓ].obj G) :=
    (hU.tensorLeft h𝓛U).of_iso
      ((((ordinaryTensorBifunctorIso ℓ _).app _).app _) ≪≫ eU.symm)
  rw [sheafSwan_eq_lissePointSwan G U hGU, sheafSwan_eq_lissePointSwan F U hU]
  unfold lissePointSwan
  split_ifs with hc
  · let c := hc.some
    have := c.isMaximal
    have : Nonempty (⊤ : C.Opens) := ⟨⟨z, trivial⟩⟩
    have h𝓛T : IsAdicLisseSheaf (((⊤ : C.Opens).ι)^*ᵃ[ℓ].obj 𝓛) := h𝓛.upperStar _
    refine completionSwan_eq_of_iso_tensor_line U ℓ (H := ⟨_, h𝓛U⟩) eU ?_ ?_ c.datum
    · rw [FiniteRepresentation.rank_eq_of_equiv (boundaryMonodromyRestrictionEquiv C U ℓ c.W
        ⟨_, h𝓛U⟩ c.Q)]
      exact (finrank_genericMonodromy C U ℓ ⟨_, h𝓛U⟩).trans
        ((finrank_geometricStalkFunctor_upperStar _ _ _).trans (hrank _ _))
    · intro g hg
      let eT : FiniteRepresentation.Equiv (boundaryMonodromy C U ℓ c.W ⟨_, h𝓛U⟩ c.Q)
          (boundaryMonodromy C ⊤ ℓ c.W ⟨_, h𝓛T⟩ c.Q) :=
        FiniteRepresentation.equivOfIso ((fieldMonodromyFunctor ℓ _ _).mapIso
          (ObjectProperty.isoMk _ ((adicUpperStarCompIso ℓ ((henselianPoint_ι U c.W c.Q).trans
            (henselianPoint_ι ⊤ c.W c.Q).symm)).app 𝓛)))
      exact FiniteRepresentation.representation_eq_one_of_equiv_restrict
        (eT.trans (boundaryMonodromyRestrictionEquiv C ⊤ ℓ c.W ⟨_, h𝓛T⟩ c.Q))
        (genericMonodromy_eq_one_of_mem_inertia C ⊤ ℓ c.W c.isAffineOpen c.Q
          boundaryStalkInertia k hℓ _ z hz c.mem trivial c.comap_eq hg)
  · rfl

set_option synthInstance.maxHeartbeats 400000 in
/-- On a smooth curve `C` over a finite field `k` with `ℓ` invertible in `k`, if every cohomology
sheaf of `K'` is the tensor product of the corresponding cohomology sheaf of `K` with a lisse
sheaf `𝓛` of rank one on `C`, then `K'` and `K` have the same Swan term at every closed
point. -/
theorem localSwanTerm_eq_of_iso_tensor_line (k : Type u) [Field k] [Finite k] (hℓ : (ℓ : k) ≠ 0)
    (C : Scheme.{u}) [IsIntegral C] [TopologicalSpace.NoetherianSpace C] [C.Over (Spec (.of k))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
    {K K' : Dᵇc(C)⟦Profinite.padicAlgClRingObj ℓ⟧} {𝓛 : ProEtale.AdicSheaf ℓ C}
    (e : ∀ i : ℤ, Nonempty (curveCohomologySheaf ℓ C K' i ≅ curveCohomologySheaf ℓ C K i ⊗ 𝓛))
    (h𝓛 : IsAdicLisseSheaf 𝓛)
    (hrank : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ C),
      Module.finrank (PadicAlgCl ℓ)
        ((WeilCoefficients.toModuleCat ℓ).obj ((geometricStalkFunctor ℓ s).obj 𝓛)) = 1)
    (z : C) (hz : IsClosed ({z} : Set C)) :
    localSwanTerm C ℓ K' z = localSwanTerm C ℓ K z := by
  obtain ⟨U, hU, hlisse⟩ := exists_isAdicLisseSheaf_curveCohomologySheaf ℓ C K
  unfold localSwanTerm
  refine finsum_congr fun i => ?_
  obtain ⟨ei⟩ := e i
  rw [sheafSwan_eq_of_iso_tensor_line ℓ k hℓ C ei h𝓛 hrank U (hlisse i) z hz]

end Sheaf

end Langlands.Henniart.Laumon
