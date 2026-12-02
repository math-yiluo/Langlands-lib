import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.FieldMonodromyBaseChange
import Langlands.Correspondence.Laumon.FieldMonodromyLadic
import Langlands.Correspondence.Laumon.FieldMonodromy.GaloisAut
import Langlands.Correspondence.Laumon.GaloisTransportTopology
import Langlands.Correspondence.HenniartLadicInduction
import Langlands.Weil.Representation.InductionAlongReciprocity

/-!
# The monodromy of the direct image along a finite separable extension of fields

Let `L / K` be a finite separable extension, `ΩK` and `ΩL` separable closures of `K` and `L`,
and `τ : ΩL ≃+* ΩK` a ring isomorphism restricting to the identity of `K`. For a lisse
`ℓ`-adic sheaf `G` on `Spec L`, the direct image `g_* G` along the finite étale morphism
`g : Spec L → Spec K` is lisse, and its monodromy representation of `Gal(ΩK/K)` is induced from
the monodromy representation of `G` along `galoisTransportHom τ hτ : Gal(ΩL/L) → Gal(ΩK/K)`,
`σ ↦ τ σ τ⁻¹` (`nonempty_equiv_fieldMonodromyRepresentation_lisseLowerStar`). This is an
`ℓ`-adic comparison for any finite separable extension. Raynaud, Séminaire Bourbaki 286, §4,
proof of Lemme 2 (printed p. 134), has an analogue for a finite Galois extension `K' / K` and a
constant sheaf `A'` killed by `ℓ` on the normalization `C'` of a curve `C` in `K'`. There the
restriction `A_η` of `A = f_* A'` to the generic point `η` of `C` is given by the induced bimodule
`A_η̄ = Hom(Gal(K'/K), M')`. Here `M'` is the stalk of `A'` at a geometric generic point of `C'`,
and Raynaud writes `G` for `Gal(K'/K)`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

-- Use the instances with which the lisse stalk functor was defined.
attribute [-instance] ModuleCat.instIsRightAdjointForgetLinearMapIdCarrier
  ModuleCat.isGrothendieckAbelian_of_commRing
  CategoryTheory.hasGlobalSectionsFunctor_of_hasLimitsOfShape

namespace Langlands.Henniart.Laumon

open ProEtale FiniteRepresentation InductionAlong Langlands.Henniart.LocalNumerical


section Field

variable (ℓ : ℕ) [Fact ℓ.Prime] {K L ΩK ΩL : Type u} [Field K] [Field L] [Field ΩK]
  [Field ΩL] [Algebra K L] [Algebra K ΩK] [IsSepClosure K ΩK] [Algebra L ΩL]
  [IsSepClosure L ΩL] [Algebra K ΩL] [IsScalarTower K L ΩL]
  (τ : ΩL ≃+* ΩK)
  (hτ : ∀ a : K, τ (algebraMap L ΩL (algebraMap K L a)) = algebraMap K ΩK a)

local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap K L))
local notation "E" => PadicAlgCl ℓ

/-- The spectrum of a finite extension is finite over the spectrum of the base. -/
instance isFinite_specMap_algebraMap [FiniteDimensional K L] : IsFinite g := by
  rw [IsFinite.SpecMap_iff]
  exact RingHom.finite_algebraMap.mpr inferInstance

/-- The spectrum of a finite separable extension is étale over the spectrum of the base. -/
instance etale_specMap_algebraMap [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    Etale g := by
  have : Algebra.FormallyEtale K L := Algebra.FormallyEtale.of_isSeparable K L
  have : Algebra.FinitePresentation K L := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.Etale K L := ⟨inferInstance, inferInstance⟩
  rw [HasRingHomProperty.Spec_iff (P := @Etale)]
  exact RingHom.etale_algebraMap.mpr this

variable (K L) in
/-- The direct image of a lisse sheaf along `Spec L → Spec K`, for a finite separable extension
`L / K`, as a lisse sheaf (weil-conjectures's `IsAdicLisseSheaf.lowerStar_of_finite_etale`). -/
def lisseLowerStar [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (G : LisseSheaf ℓ (Spec (.of L))) : LisseSheaf ℓ (Spec (.of K)) :=
  ⟨(g)_*ᵃ[ℓ].obj G.obj, G.property.lowerStar_of_finite_etale g⟩

/-- The inverse `τ⁻¹ : ΩK → ΩL`, as a `K`-algebra map. -/
def galoisTransportSymm : ΩK →ₐ[K] ΩL :=
  { τ.symm.toRingHom with
    commutes' := fun a => by
      change τ.symm (algebraMap K ΩK a) = algebraMap K ΩL a
      rw [← hτ a, RingEquiv.symm_apply_apply, IsScalarTower.algebraMap_apply K L ΩL] }

omit [IsSepClosure K ΩK] [IsSepClosure L ΩL] in
theorem galoisTransportSymm_galoisTransportHom (σ : Gal(ΩL/L)) (x : ΩK) :
    galoisTransportSymm τ hτ (galoisTransportHom τ hτ σ x) =
      σ (galoisTransportSymm τ hτ x) := by
  change τ.symm (τ (σ (τ.symm x))) = σ (τ.symm x)
  rw [RingEquiv.symm_apply_apply]

/-- The pullback of a morphism of lisse sheaves along `Spec L → Spec K`. -/
abbrev lisseUpperStarMap {F F' : LisseSheaf ℓ (Spec (.of K))} (a : F ⟶ F') :
    F.upperStar ℓ g ⟶ F'.upperStar ℓ g :=
  ObjectProperty.homMk ((g)^*ᵃ[ℓ].map a.hom)

/-- **Restriction of field monodromy along the Galois embedding.** The monodromy of the
pullback of a lisse sheaf `F` from `Spec K` to `Spec L` is the restriction of the monodromy of
`F` along `galoisTransportHom τ hτ`, through the stalk comparison `fieldMonodromyBaseChange`
for the embedding `τ⁻¹ : ΩK → ΩL`. -/
def fieldMonodromyTransportEquiv (F : LisseSheaf ℓ (Spec (.of K))) :
    FiniteRepresentation.Equiv
      (restrict (galoisTransportHom τ hτ) (fieldMonodromyRepresentation ℓ K ΩK F))
      (fieldMonodromyRepresentation ℓ L ΩL (F.upperStar ℓ g)) :=
  Representation.Equiv.mk (fieldMonodromyBaseChange (L := L) (galoisTransportSymm τ hτ) F)
    fun σ => LinearMap.ext fun v =>
      fieldMonodromyBaseChange_commutes (L := L) (galoisTransportSymm τ hτ) F
        (galoisTransportHom τ hτ σ) σ (galoisTransportSymm_galoisTransportHom τ hτ σ) v

/-- `fieldMonodromyTransportEquiv`, as an isomorphism. -/
def fieldMonodromyTransportIso (F : LisseSheaf ℓ (Spec (.of K))) :
    (restrictFunctor (galoisTransportHom τ hτ)).obj ((fieldMonodromyFunctor ℓ K ΩK).obj F) ≅
      (fieldMonodromyFunctor ℓ L ΩL).obj (F.upperStar ℓ g) :=
  isoOfEquiv (fieldMonodromyTransportEquiv ℓ τ hτ F)

/-- `fieldMonodromyTransportIso` is natural. -/
theorem fieldMonodromyTransportIso_naturality {F F' : LisseSheaf ℓ (Spec (.of K))}
    (a : F ⟶ F') :
    (restrictFunctor (galoisTransportHom τ hτ)).map ((fieldMonodromyFunctor ℓ K ΩK).map a) ≫
        (fieldMonodromyTransportIso ℓ τ hτ F').hom =
      (fieldMonodromyTransportIso ℓ τ hτ F).hom ≫
        (fieldMonodromyFunctor ℓ L ΩL).map (lisseUpperStarMap ℓ a) := by
  apply (homEquiv _ _).injective
  apply Representation.IntertwiningMap.ext
  exact LinearMap.ext fun v =>
    fieldMonodromyBaseChange_naturality (L := L) (galoisTransportSymm τ hτ) a v

variable [FiniteDimensional K L] [Algebra.IsSeparable K L]

/-- The counit `g^* g_* G ⟶ G` of the adjunction `g^* ⊣ g_*`, on lisse sheaves. -/
abbrev lisseLowerStarCounit (G : LisseSheaf ℓ (Spec (.of L))) :
    (lisseLowerStar ℓ K L G).upperStar ℓ g ⟶ G :=
  ObjectProperty.homMk ((adicUpperStarLowerStarAdjunction ℓ g).counit.app G.obj)

/-- The map of monodromy representations attached to the counit by Frobenius reciprocity:
`v ↦ (x ↦ ε (bc (x • v)))`, from the monodromy of `g_* G` to the induced representation. -/
def lisseLowerStarInduceHom (G : LisseSheaf ℓ (Spec (.of L))) :
    (fieldMonodromyFunctor ℓ K ΩK).obj (lisseLowerStar ℓ K L G) ⟶
      induceAlong.{0, u, u, u + 1} (galoisTransportHom τ hτ) (galoisTransportHom_injective τ hτ)
        ((fieldMonodromyFunctor ℓ L ΩL).obj G) :=
  induceAlongLift.{0, u, u, u + 1}
    ((fieldMonodromyTransportIso ℓ τ hτ (lisseLowerStar ℓ K L G)).hom ≫
      (fieldMonodromyFunctor ℓ L ΩL).map (lisseLowerStarCounit ℓ G))

theorem restrict_map_comp_lisseLowerStarInduceHom_comp_eval (G : LisseSheaf ℓ (Spec (.of L)))
    {F : LisseSheaf ℓ (Spec (.of K))} (a : F ⟶ lisseLowerStar ℓ K L G) :
    (restrictFunctor (galoisTransportHom τ hτ)).map
        ((fieldMonodromyFunctor ℓ K ΩK).map a ≫ lisseLowerStarInduceHom ℓ τ hτ G) ≫
      induceAlongEval.{0, u, u, u + 1} (galoisTransportHom τ hτ)
        (galoisTransportHom_injective τ hτ) ((fieldMonodromyFunctor ℓ L ΩL).obj G) =
    (fieldMonodromyTransportIso ℓ τ hτ F).hom ≫
      (fieldMonodromyFunctor ℓ L ΩL).map (lisseUpperStarMap ℓ a ≫ lisseLowerStarCounit ℓ G) := by
  rw [Functor.map_comp, Category.assoc, lisseLowerStarInduceHom,
    restrict_induceAlongLift_comp_eval, ← Category.assoc,
    fieldMonodromyTransportIso_naturality, Category.assoc, ← Functor.map_comp]

/-- The pullback followed by the counit is the inverse of the adjunction bijection. -/
theorem lisseUpperStarMap_comp_lisseLowerStarCounit (G : LisseSheaf ℓ (Spec (.of L)))
    {F : LisseSheaf ℓ (Spec (.of K))} (a : F ⟶ lisseLowerStar ℓ K L G) :
    (lisseUpperStarMap ℓ a ≫ lisseLowerStarCounit ℓ G).hom =
      ((adicUpperStarLowerStarAdjunction ℓ g).homEquiv _ _).symm a.hom := by
  exact ((adicUpperStarLowerStarAdjunction ℓ g).homEquiv_counit _ _ _).symm

/-- **The monodromy of a finite separable direct image is induced.** For a finite separable
extension `L / K`, separable closures `ΩK`, `ΩL` and `τ : ΩL ≃+* ΩK` restricting to the identity
of `K`, the monodromy representation of the direct image `g_* G` of a lisse sheaf `G` along
`g : Spec L → Spec K` is equivalent to the representation induced from that of `G` along
`galoisTransportHom τ hτ`. -/
theorem nonempty_equiv_fieldMonodromyRepresentation_lisseLowerStar
    (G : LisseSheaf ℓ (Spec (.of L))) :
    Nonempty (FiniteRepresentation.Equiv
      (fieldMonodromyRepresentation ℓ K ΩK (lisseLowerStar ℓ K L G))
      (induceAlong (galoisTransportHom τ hτ) (galoisTransportHom_injective τ hτ)
        (fieldMonodromyRepresentation ℓ L ΩL G))) := by
  have hK := fieldGaloisToAut_isHomeomorph K ΩK
  have hL := fieldGaloisToAut_isHomeomorph L ΩL
  have := fieldMonodromyFunctor_full ℓ hK.surjective
  have := fieldMonodromyFunctor_faithful ℓ K ΩK
  have := fieldMonodromyFunctor_full ℓ hL.surjective
  have := fieldMonodromyFunctor_faithful ℓ L ΩL
  let P := lisseLowerStar ℓ K L G
  let ι := galoisTransportHom τ hτ
  let hι := galoisTransportHom_injective τ hτ
  let A := (fieldMonodromyFunctor ℓ L ΩL).obj G
  let Φ := lisseLowerStarInduceHom ℓ τ hτ G
  let ev := induceAlongEval.{0, u, u, u + 1} ι hι A
  let adj := adicUpperStarLowerStarAdjunction ℓ g
  -- the induced representation is continuous, hence a monodromy representation
  have hQ : IsLadicContinuous ℓ (induceAlong.{0, u, u, u + 1} ι hι A) :=
    isLadicContinuous_induceAlong ℓ ι hι (isOpen_range_galoisTransportHom τ hτ)
      (continuous_rangeInverse_galoisTransportHom τ hτ)
      (isLadicContinuous_fieldMonodromyRepresentation ℓ hL.continuous G)
  obtain ⟨F₀, ⟨e₀⟩⟩ := exists_fieldMonodromyRepresentation_equiv ℓ hK _ hQ
  let e : (fieldMonodromyFunctor ℓ K ΩK).obj F₀ ≅ induceAlong.{0, u, u, u + 1} ι hι A :=
    isoOfEquiv e₀
  let M := fieldMonodromyFunctor ℓ K ΩK
  -- `a ↦ M a ≫ Φ` is injective on endomorphisms of `g_* G`
  have hinj : ∀ a b : P ⟶ P, M.map a ≫ Φ = M.map b ≫ Φ → a = b := by
    intro a b hab
    have h := congrArg (fun χ => (restrictFunctor ι).map χ ≫ ev) hab
    simp only [ev, Φ] at h
    rw [restrict_map_comp_lisseLowerStarInduceHom_comp_eval,
      restrict_map_comp_lisseLowerStarInduceHom_comp_eval] at h
    have h' := (fieldMonodromyFunctor ℓ L ΩL).map_injective ((cancel_epi _).mp h)
    have h'' : (lisseUpperStarMap ℓ a ≫ lisseLowerStarCounit ℓ G).hom =
        (lisseUpperStarMap ℓ b ≫ lisseLowerStarCounit ℓ G).hom := by rw [h']
    rw [lisseUpperStarMap_comp_lisseLowerStarCounit,
      lisseUpperStarMap_comp_lisseLowerStarCounit] at h''
    exact ObjectProperty.hom_ext _ ((adj.homEquiv _ _).symm.injective h'')
  -- the isomorphism `M F₀ ≅ Q` is of the form `M a ≫ Φ`
  have hsurj : ∃ a : F₀ ⟶ P, M.map a ≫ Φ = e.hom := by
    let c : F₀.upperStar ℓ g ⟶ G := (fieldMonodromyFunctor ℓ L ΩL).preimage
      ((fieldMonodromyTransportIso ℓ τ hτ F₀).inv ≫ (restrictFunctor ι).map e.hom ≫ ev)
    let a : F₀ ⟶ P := ObjectProperty.homMk (adj.homEquiv _ _ c.hom)
    have hc : lisseUpperStarMap ℓ a ≫ lisseLowerStarCounit ℓ G = c := by
      apply ObjectProperty.hom_ext
      rw [lisseUpperStarMap_comp_lisseLowerStarCounit]
      exact (adj.homEquiv _ _).symm_apply_apply c.hom
    refine ⟨a, induceAlong_hom_ext.{0, u, u, u + 1} ?_⟩
    change (restrictFunctor ι).map (M.map a ≫ Φ) ≫ ev = _
    rw [restrict_map_comp_lisseLowerStarInduceHom_comp_eval, hc, Functor.map_preimage,
      Iso.hom_inv_id_assoc]
  -- Yoneda: `Φ` is an isomorphism
  obtain ⟨a, ha⟩ := hsurj
  let b : P ⟶ F₀ := M.preimage (Φ ≫ e.inv)
  have hb : M.map b = Φ ≫ e.inv := M.map_preimage _
  have hab : a ≫ b = 𝟙 F₀ := M.map_injective (by
    rw [M.map_comp, hb, ← Category.assoc, ha, e.hom_inv_id, M.map_id])
  have hba : b ≫ a = 𝟙 P := hinj _ _ (by
    rw [M.map_comp, Category.assoc, ha, hb, Category.assoc, e.inv_hom_id, Category.comp_id,
      M.map_id, Category.id_comp])
  have : IsIso b := ⟨a, hba, hab⟩
  have : IsIso (Φ ≫ e.inv) := hb ▸ (inferInstance : IsIso (M.map b))
  have hΦ : IsIso Φ := IsIso.of_isIso_comp_right Φ e.inv
  exact ⟨equivOfIso (@asIso _ _ _ _ Φ hΦ)⟩

end Field

end Langlands.Henniart.Laumon
