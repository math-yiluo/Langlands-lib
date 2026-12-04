import Langlands.Correspondence.Laumon.FieldMonodromyPullback
import Langlands.Correspondence.Laumon.LocalFourierInverse
import Langlands.Correspondence.Laumon.EndConstantsGalois
import Langlands.Correspondence.Laumon.CompletionRamificationProof
import Langlands.Correspondence.Laumon.SlopeSummandTwist
import Langlands.Correspondence.Laumon.CohomologySheafTensorFlat
import Langlands.Correspondence.Laumon.FourierKernelLine
import Langlands.Correspondence.Laumon.TensorLineMonodromy

/-!
# The monodromy of the arithmetic Tate line on the punctured end

The arithmetic Tate line `ℚ̄_ℓ(d)` on the spectrum of a
field `K` over a field `k` in which `ℓ` is invertible (`fieldTateLine`) has one-dimensional
monodromy (`fieldTateLine_rank`). On the punctured end trait, the Tate line `ℚ̄_ℓ(1)`
(`localFourierEndTateLine`) is the pullback of the Tate line of `Spec k`, so its monodromy factors
through the restriction `constantsGalois k` to the constants: it is trivial on every automorphism
fixing the constants (`localFourierEndTateLine_monodromy_of_constantsGalois_eq_one`). Hence it is
a character trivial on the image of the wild inertia of the completion
(`exists_localFourierEndTateLine_character`).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

section FieldTateLine

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [NeZero (ℓ : k)] {K : Type u} [Field K]

/-- The arithmetic Tate line `ℚ̄_ℓ(d)` on `Spec K`, for a field `K` over a field `k` in which
`ℓ` is invertible: the `ℓ`-adic sheaf of the Tate twist `ProEtale.tateTwist`, lisse because it is
locally free. -/
def fieldTateLine (f : Spec (.of K) ⟶ Spec (.of k)) (d : ℤ) :
    ProEtale.LisseSheaf ℓ (Spec (.of K)) :=
  ⟨(ProEtale.adicSheafEquivCondensedMod ℓ (Spec (.of K))).inverse.obj
      (ProEtale.tateTwist (Spec (.of K)) ℓ d),
    ProEtale.isAdicLisseSheaf_inverse_obj_of_isLocallyFree (ProEtale.isLocallyFree_tateTwist ℓ f d)⟩

/-- The rank of the monodromy of a lisse sheaf on `Spec K` is the dimension of its geometric
stalk at `fieldGeometricPoint K Ω`. -/
theorem fieldMonodromyRepresentation_rank_eq {Ω : Type u} [Field Ω] [Algebra K Ω]
    [IsSepClosure K Ω] (G : ProEtale.LisseSheaf ℓ (Spec (.of K))) :
    (fieldMonodromyRepresentation ℓ K Ω G).rank =
      Module.finrank (PadicAlgCl ℓ) ((WeilCoefficients.toModuleCat ℓ).obj
        ((ProEtale.geometricStalkFunctor ℓ (fieldGeometricPoint K Ω)).obj G.obj)) :=
  rfl

/-- The Tate twist `ℚ̄_ℓ(d)` of `Spec K` has a line as stalk at every geometric point. -/
theorem finrank_geometricStalkFunctor_tateTwist (f : Spec (.of K) ⟶ Spec (.of k)) (d : ℤ)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (t : Spec (.of Ω) ⟶ Spec (.of K)) :
    Module.finrank (PadicAlgCl ℓ) ((WeilCoefficients.toModuleCat ℓ).obj
      ((ProEtale.geometricStalkFunctor ℓ t).obj
        ((ProEtale.adicSheafEquivCondensedMod ℓ (Spec (.of K))).inverse.obj
          (ProEtale.tateTwist (Spec (.of K)) ℓ d)))) = 1 := by
  have e := upperStarTateTwistIsoUnitOfIsSepClosed ℓ f t d
  have h := ProEtale.finrank_geometricStalkFunctor_inverse_obj_comp_of_iso_regular
    (ℓ := ℓ) t e (𝟙 _)
  rwa [Category.id_comp] at h

/-- **The Tate line has rank one**: its stalk at a geometric point is a line, since the Tate
twist pulls back to the unit along a point with values in a separably closed field. -/
theorem fieldTateLine_rank (f : Spec (.of K) ⟶ Spec (.of k)) (d : ℤ) (Ω : Type u) [Field Ω]
    [Algebra K Ω] [IsSepClosure K Ω] :
    (fieldMonodromyRepresentation ℓ K Ω (fieldTateLine ℓ f d)).rank = 1 :=
  (fieldMonodromyRepresentation_rank_eq ℓ (fieldTateLine ℓ f d)).trans
    (finrank_geometricStalkFunctor_tateTwist ℓ f d (fieldGeometricPoint K Ω))

end FieldTateLine

section EndTateLine

attribute [local instance] endConstantsAlgebra

variable (k : Type u) [Field k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "E" => PadicAlgCl ℓ
local notation "K" => endField k
local notation "ΩK" => endGenericClosure k

/-- The inclusion of `k` into `endField k`: the composite `k → endRing k → endField k`, whose
spectrum is `puncturedEndToBase k e`. -/
abbrev endFieldConstantHom : k →+* K :=
  (endRing k).subtype.comp (endConstantHom k)

/-- The Tate line of `Spec k`. -/
abbrev baseTateLine : ProEtale.LisseSheaf ℓ (Spec (.of k)) :=
  haveI : NeZero (ℓ : k) := ProEtale.CondensedRing.neZero_natCast_of_ringChar_ne ℓ
  fieldTateLine ℓ (𝟙 (Spec (.of k))) 1

/-- **The Tate line of the punctured end is pulled back from `Spec k`.** -/
def localFourierEndTateLineIso (e : FourierEnd) :
    localFourierEndTateLine (k := k) ℓ e ≅
      (baseTateLine k ℓ).upperStar ℓ (Spec.map (CommRingCat.ofHom (endFieldConstantHom k))) :=
  haveI : NeZero (ℓ : k) := ProEtale.CondensedRing.neZero_natCast_of_ringChar_ne ℓ
  ObjectProperty.isoMk _
    ((ProEtale.adicSheafEquivCondensedMod ℓ (puncturedEnd k e)).inverse.mapIso
        (ProEtale.upperStarTateTwistIso ℓ (Spec.map (CommRingCat.ofHom (endFieldConstantHom k)))
          (𝟙 (Spec (.of k))) 1).symm ≪≫
      (ProEtale.upperStarCondensedModInverseIso ℓ
        (Spec.map (CommRingCat.ofHom (endFieldConstantHom k)))).app
        (ProEtale.tateTwist (Spec (.of k)) ℓ 1))

/-- The monodromy of a lisse sheaf transported along an isomorphism of lisse sheaves. -/
theorem fieldMonodromy_iso {L Ω : Type u} [Field L] [Field Ω] [Algebra L Ω] [IsSepClosure L Ω]
    {G H : ProEtale.LisseSheaf ℓ (Spec (.of L))} (i : G ≅ H) (g : Gal(Ω/L))
    (hH : ∀ w, fieldMonodromy ℓ L Ω H g w = w)
    (v : ProEtale.LisseMonodromy.StalkSpace (fieldGeometricPoint L Ω) G) :
    fieldMonodromy ℓ L Ω G g v = v := by
  let s := ((WeilCoefficients.toModuleCat ℓ).mapIso
    ((ProEtale.lisseStalk ℓ (fieldGeometricPoint L Ω)).mapIso i)).toLinearEquiv
  apply s.injective
  have hn := ProEtale.LisseMonodromy.rep_naturality
    (ProEtale.universalLisseMonodromy ℓ (Spec (.of L)) Ω) _ i.hom (fieldGaloisToAut L Ω g) v
  change lisseStalkMap ℓ L Ω i.hom (fieldMonodromy ℓ L Ω G g v) = lisseStalkMap ℓ L Ω i.hom v
  exact hn.trans (hH _)

/-- The two embeddings of `k` into `endGenericClosure k` agree: the one through the constants
`endConstants k` and the one through `endField k` by `endFieldConstantHom k`. -/
theorem endConstants_algebraMap (x : k) :
    (endConstants k).subtype (algebraMap k (endConstants k) x) =
      algebraMap K ΩK (endFieldConstantHom k x) :=
  rfl

variable [Finite k]

/-- **The Tate line is trivial on the automorphisms fixing the constants.** If the restriction
of `τ` to the constants `endConstants k` is trivial, `τ` acts trivially on the stalk of the
Tate line `ℚ̄_ℓ(1)` of the punctured end. -/
theorem localFourierEndTateLine_monodromy_of_constantsGalois_eq_one (e : FourierEnd)
    (τ : Gal(ΩK/K)) (hτ : constantsGalois k τ = 1)
    (v : ProEtale.LisseMonodromy.StalkSpace (fieldGeometricPoint K ΩK)
      (localFourierEndTateLine (k := k) ℓ e)) :
    fieldMonodromy ℓ K ΩK (localFourierEndTateLine (k := k) ℓ e) τ v = v := by
  have := isSepClosure_endConstants k
  refine fieldMonodromy_iso (L := K) (Ω := ΩK) ℓ (localFourierEndTateLineIso k ℓ e) τ
    (fun w => ?_) v
  let P := fieldMonodromyPullback (L := K) (Ω := endConstants k) (ΩL := ΩK)
    (endFieldConstantHom k) (endConstants k).subtype (endConstants_algebraMap k)
    (baseTateLine k ℓ)
  obtain ⟨u, rfl⟩ := P.surjective w
  have hc := fieldMonodromyPullback_commutes (L := K) (Ω := endConstants k) (ΩL := ΩK)
    (endFieldConstantHom k) (endConstants k).subtype (endConstants_algebraMap k)
    (baseTateLine k ℓ) (constantsGalois k τ) τ (fun x => constantsGalois_apply τ x) u
  have h1 : fieldMonodromy ℓ k (endConstants k) (baseTateLine k ℓ) (constantsGalois k τ) u = u :=
    (congrArg (fun σ => fieldMonodromy ℓ k (endConstants k) (baseTateLine k ℓ) σ u) hτ).trans
      (LinearMap.congr_fun (map_one (fieldMonodromy ℓ k (endConstants k) (baseTateLine k ℓ))) u)
  exact hc.symm.trans (congrArg P h1)

omit [Finite k] in
/-- The Tate line of the punctured end has one-dimensional monodromy. -/
theorem localFourierEndTateLine_rank (e : FourierEnd) :
    (fieldMonodromyRepresentation ℓ K ΩK (localFourierEndTateLine (k := k) ℓ e)).rank = 1 :=
  haveI : NeZero (ℓ : k) := ProEtale.CondensedRing.neZero_natCast_of_ringChar_ne ℓ
  fieldTateLine_rank ℓ (puncturedEndToBase k e) 1 ΩK

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

/-- **The Tate line of the punctured end is a character trivial on wild inertia.** Its
monodromy is multiplication by a character `χ` of `Gal(endGenericClosure k/endField k)`, and
`χ` is trivial on the image under `completionRestriction k` of the wild inertia of the
completion `k((t))`. -/
theorem exists_localFourierEndTateLine_character (e : FourierEnd) :
    ∃ χ : Gal(ΩK/K) →* Eˣ,
      (∀ g v, fieldMonodromy ℓ K ΩK (localFourierEndTateLine (k := k) ℓ e) g v =
        (χ g : E) • v) ∧
      ∀ h : Gal(SeparableClosure (LaurentSeries k)/LaurentSeries k),
        h ∈ Langlands.Ramification.Local.localWildInertia (LaurentSeries k)
            (SeparableClosure (LaurentSeries k)) →
          χ (completionRestriction k h) = 1 := by
  let B := fieldMonodromyRepresentation ℓ K ΩK (localFourierEndTateLine (k := k) ℓ e)
  have hr : B.rank = 1 := localFourierEndTateLine_rank k ℓ e
  refine ⟨FiniteRepresentation.determinantCharacter B,
    fun g v => FiniteRepresentation.representation_apply_eq_determinantCharacter_smul B hr g v,
    fun h hh => ?_⟩
  have hI : completionRestriction k h ∈ (endUnramifiedField k).fixingSubgroup := by
    rw [← (henselianCompletionRamification k).1]
    exact Subgroup.mem_map_of_mem (completionRestriction k)
      (localWildInertia_le_absoluteInertia (LaurentSeries k) (SeparableClosure (LaurentSeries k))
        hh)
  have hτ := (constantsGalois_eq_one_iff (completionRestriction k h)).2 hI
  have : Nontrivial B := Module.nontrivial_of_finrank_eq_succ (R := E) (M := B) (n := 0) hr
  obtain ⟨v, hv⟩ := exists_ne (0 : B)
  have h2 : (FiniteRepresentation.determinantCharacter B (completionRestriction k h) : E) • v =
      v :=
    (FiniteRepresentation.representation_apply_eq_determinantCharacter_smul B hr _ v).symm.trans
      (localFourierEndTateLine_monodromy_of_constantsGalois_eq_one k ℓ e _ hτ v)
  exact Units.val_eq_one.mp (smul_left_injective E hv (h2.trans (one_smul E v).symm))

end EndTateLine

end Langlands.Henniart.Laumon
