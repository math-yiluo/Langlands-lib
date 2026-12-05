import Langlands.Correspondence.Laumon.CurvePerverseOriginGenericConeInputs
import Langlands.Correspondence.Laumon.ClosedStalkVanishingProof
import Langlands.Correspondence.Laumon.CurvePerverseLocalTerms
import Langlands.Correspondence.Laumon.PuncturedEndGenericPoint
import Langlands.Correspondence.Laumon.EndPointCharts
import Langlands.Correspondence.Laumon.CohomologySheafConstructible
import Langlands.Cohomology.HyperextSecondPage
import Langlands.Correspondence.Laumon.TraitSpecializationFibres
import WeilConjectures.SixFunctors.ProEtale.Adic.CondensedModelUpperStarComp

/-!
# The generic cone at the origin from the injectivity of specialization

This file proves `Langlands.Henniart.Laumon.CurvePerverseOriginGenericConeReductionStatement`
(module `CurvePerverseOriginGenericConeInputs`): the injectivity on `𝓗⁻¹` of the specialization
map of a perverse complex at the origin implies that the generic cone of the specialization map is
a lisse sheaf placed in degree `−1` (Laumon 1987, (2.2.1) and the proof of Lemme (2.2.1.1),
printed p. 155; Beilinson–Bernstein–Deligne 1982, (4.0.1)–(4.0.2), printed p. 102).

* `isZero_homology_leftDerivedUpperStar_of_isZero_restrict`: if the restriction of the cohomology
  sheaf `𝓗ⁿK` to an open `U` vanishes, then `Hⁿ(Lg^* K)` vanishes for every morphism `g` with
  image in `U`.
* `isZero_homology_obj₃_of_isZero`, `isZero_homology_obj₃_of_mono`: two consequences of the long
  exact cohomology sequence of a distinguished triangle in a derived category.
* `curvePerverseOriginGenericConeReduction`: the reduction.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- If `Hⁿ(K)` vanishes, so does `Hⁿ(Lg^* K)`. -/
theorem isZero_homology_leftDerivedUpperStar {W X : Scheme.{u}} (g : W ⟶ X)
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab)
      (condensedRingObj Λ X))) (n : ℤ)
    (hK : IsZero ((DerivedCategory.homologyFunctor _ n).obj K)) :
    IsZero ((DerivedCategory.homologyFunctor _ n).obj ((L((g)^*⟦Λ⟧)).obj K)) :=
  ((g)^*⟦Λ⟧.map_isZero hK).of_iso ((leftDerivedUpperStarHomologyIso Λ g n).app K).symm

/-- If the pullback `g^* Hⁿ(K)` vanishes, so does `Hⁿ(Lg^* K)`. -/
theorem isZero_homology_leftDerivedUpperStar_of_isZero_upperStar {W X : Scheme.{u}} (g : W ⟶ X)
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab)
      (condensedRingObj Λ X))) (n : ℤ)
    (hK : IsZero ((g)^*⟦Λ⟧.obj ((DerivedCategory.homologyFunctor _ n).obj K))) :
    IsZero ((DerivedCategory.homologyFunctor _ n).obj ((L((g)^*⟦Λ⟧)).obj K)) :=
  hK.of_iso ((leftDerivedUpperStarHomologyIso Λ g n).app K).symm

/-- If `Hⁿ(L(g ≫ f)^* K)` vanishes, so does `Hⁿ(Lg^* Lf^* K)`. -/
theorem isZero_homology_leftDerivedUpperStar_comp {V W X : Scheme.{u}} (f : W ⟶ X) (g : V ⟶ W)
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab)
      (condensedRingObj Λ X))) (n : ℤ)
    (h : IsZero ((DerivedCategory.homologyFunctor _ n).obj ((L((g ≫ f)^*⟦Λ⟧)).obj K))) :
    IsZero ((DerivedCategory.homologyFunctor _ n).obj
      ((L((g)^*⟦Λ⟧)).obj ((L((f)^*⟦Λ⟧)).obj K))) :=
  h.of_iso ((DerivedCategory.homologyFunctor _ n).mapIso
    ((leftDerivedUpperStarComp Λ g f).app K)).symm

section Triangle

variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
  (T : Triangle (DerivedCategory C)) (hT : T ∈ distTriang _)

include hT

/-- For a distinguished triangle `T`, if `Hⁿ(T.obj₂)` and `Hⁿ⁺¹(T.obj₁)` vanish, so does
`Hⁿ(T.obj₃)`. -/
theorem isZero_homology_obj₃_of_isZero (n : ℤ)
    (h₂ : IsZero ((DerivedCategory.homologyFunctor C n).obj T.obj₂))
    (h₁ : IsZero ((DerivedCategory.homologyFunctor C (n + 1)).obj T.obj₁)) :
    IsZero ((DerivedCategory.homologyFunctor C n).obj T.obj₃) :=
  (DerivedCategory.HomologySequence.exact₃ T hT n (n + 1) rfl).isZero_X₂
    (h₂.eq_of_src _ _) (h₁.eq_of_tgt _ _)

/-- For a distinguished triangle `T`, if `Hⁿ(T.obj₂)` vanishes and `Hⁿ⁺¹(T.mor₁)` is a
monomorphism, then `Hⁿ(T.obj₃)` vanishes. -/
theorem isZero_homology_obj₃_of_mono (n : ℤ)
    (h₂ : IsZero ((DerivedCategory.homologyFunctor C n).obj T.obj₂))
    (hm : Mono ((DerivedCategory.homologyFunctor C (n + 1)).map T.mor₁)) :
    IsZero ((DerivedCategory.homologyFunctor C n).obj T.obj₃) :=
  (DerivedCategory.HomologySequence.exact₃ T hT n (n + 1) rfl).isZero_X₂
    (h₂.eq_of_src _ _) ((DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff T hT n (n + 1) rfl).1 hm)

end Triangle

section Adic

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- If the restriction of the cohomology sheaf `𝓗ⁿK` to an open `U` vanishes, then `Hⁿ(Lg^* K)`
vanishes for every morphism `g` whose image lies in `U`. -/
theorem isZero_homology_leftDerivedUpperStar_of_isZero_restrict {W X : Scheme.{u}}
    (K : Dᵇc(X)⟦Profinite.padicAlgClRingObj ℓ⟧) (n : ℤ) (U : X.Opens) (g : W ⟶ X)
    (hg : Set.range g ⊆ U)
    (hU : IsZero ((U.ι)^*ᵃ[ℓ].obj (curveCohomologySheaf ℓ X K n))) :
    IsZero ((DerivedCategory.homologyFunctor _ n).obj
      ((L((g)^*⟦Profinite.padicAlgClRingObj ℓ⟧)).obj K.obj)) := by
  have hg' : Set.range g ⊆ Set.range U.ι := by rwa [Scheme.Opens.range_ι]
  have h₀ : IsZero ((adicSheafEquivCondensedMod ℓ U).inverse.obj
      ((U.ι)^*⟦Profinite.padicAlgClRingObj ℓ⟧.obj
        ((DerivedCategory.homologyFunctor _ n).obj K.obj))) :=
    hU.of_iso ((upperStarCondensedModInverseIso ℓ U.ι).app _)
  have h₁ : IsZero ((U.ι)^*⟦Profinite.padicAlgClRingObj ℓ⟧.obj
      ((DerivedCategory.homologyFunctor _ n).obj K.obj)) :=
    ((adicSheafEquivCondensedMod ℓ U).functor.map_isZero h₀).of_iso
      ((adicSheafEquivCondensedMod ℓ U).counitIso.app _).symm
  have h₂ := isZero_homology_leftDerivedUpperStar _ (IsOpenImmersion.lift U.ι g hg') _ n
    (isZero_homology_leftDerivedUpperStar_of_isZero_upperStar _ U.ι K.obj n h₁)
  exact h₂.of_iso ((DerivedCategory.homologyFunctor _ n).mapIso
    ((leftDerivedUpperStarCompOfEq _ (IsOpenImmersion.lift_fac U.ι g hg')).app K.obj))

end Adic

/-- **The generic cone at the origin from the injectivity of specialization.** For a complex
with perverse Weil realization, the injectivity on `𝓗⁻¹` of the specialization map at the origin
implies that the generic cone is `V[1]` for the lisse sheaf `V = 𝓗⁻¹` of the cone. -/
theorem curvePerverseOriginGenericConeReduction :
    CurvePerverseOriginGenericConeReductionStatement.{u} := by
  intro hmono k _ _ ℓ _ _ K hP h
  let KT := localFourierOriginRestriction ℓ K
  let T := (L((puncturedEndToTrait k .zero)^*⟦Profinite.padicAlgClRingObj ℓ⟧)).mapTriangle.obj
    (traitSpecializationCone (Profinite.padicAlgClRingObj ℓ) KT h)
  have hT : T ∈ distTriang _ :=
    (L((puncturedEndToTrait k .zero)^*⟦Profinite.padicAlgClRingObj ℓ⟧)).map_distinguished _
      (chosenCoconeTriangle_distinguished _)
  have hSmooth' : SmoothOfRelativeDimension 1 (affineLine k ↘ Spec (.of k)) := by
    simpa using AffineSpace.smoothOfRelativeDimension_over PUnit.{u + 1} (Spec (.of k))
  have hSmooth : SmoothOfRelativeDimension 1 (fourierLine k).hom := hSmooth'
  obtain ⟨V, hVne, -, hV⟩ := exists_open_isZero_of_isCurvePerverse closedStalkVanishing hP
  have : Nonempty V := hVne.to_subtype
  have h₂ : ∀ n : ℤ, n ≠ -1 → IsZero ((DerivedCategory.homologyFunctor _ n).obj T.obj₂) := by
    intro n hn
    apply isZero_homology_leftDerivedUpperStar_comp
    refine isZero_homology_leftDerivedUpperStar_of_isZero_restrict ℓ K n V _ ?_ (hV n hn)
    rintro _ ⟨p, rfl⟩
    rw [puncturedEndToTrait_comp_endTraitToChart_zero]
    erw [puncturedEndToLine_base]
    exact genericPoint_mem_open _ V
  have h₁ : ∀ n : ℤ, n ≠ -1 → n ≠ 0 →
      IsZero ((DerivedCategory.homologyFunctor _ n).obj T.obj₁) := by
    intro n hn₁ hn₀
    apply isZero_homology_leftDerivedUpperStar_comp
    apply isZero_homology_leftDerivedUpperStar_comp
    apply isZero_homology_leftDerivedUpperStar_comp
    exact isZero_homology_leftDerivedUpperStar_of_isZero_restrict ℓ K n ⊤ _ (by simp)
      (closedStalkVanishing k ℓ (fourierLine k) K n ⊤
        fun z _ ↦ stalkDimension_eq_zero_of_isCurvePerverse hP hn₁ hn₀ z)
  have hC : ∀ n : ℤ, n ≠ -1 → IsZero ((DerivedCategory.homologyFunctor _ n).obj T.obj₃) := by
    intro n hn
    by_cases hn₂ : n = -2
    · subst hn₂
      exact isZero_homology_obj₃_of_mono T hT (-2) (h₂ (-2) (by norm_num)) (hmono k ℓ K hP h)
    · exact isZero_homology_obj₃_of_isZero T hT n (h₂ n hn) (h₁ (n + 1) (by omega) (by omega))
  have : T.obj₃.IsGE (-1) := (DerivedCategory.isGE_iff _ _).2 fun i hi ↦ hC i (by omega)
  have : T.obj₃.IsLE (-1) := (DerivedCategory.isLE_iff _ _).2 fun i hi ↦ hC i (by omega)
  have hBC := boundedConstructible_traitSpecializationGenericCone ℓ KT
    (boundedConstructible_leftDerivedUpperStar_obj_of_scheme _ _ K.obj K.property) h
  refine ⟨⟨curveCohomologySheaf ℓ _ ⟨T.obj₃, hBC⟩ (-1),
    (isAdicConstructibleSheaf_curveCohomologySheaf ℓ _ _ (-1)).isAdicLisseSheaf_of_isField⟩, ⟨?_⟩⟩
  exact Langlands.Cohomology.HyperextSpectralSequence.isoSingleHomology T.obj₃ (-1) ≪≫
    (DerivedCategory.singleFunctor _ (-1)).mapIso
      ((adicSheafEquivCondensedMod ℓ (puncturedEnd k .zero)).counitIso.app _).symm ≪≫
    ((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by norm_num)).symm.app _

end Langlands.Henniart.Laumon
