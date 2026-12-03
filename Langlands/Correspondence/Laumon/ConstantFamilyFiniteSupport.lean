import Langlands.Correspondence.Laumon.StrictNearbyCyclesBoundedConstructibleProof
import Langlands.Correspondence.Laumon.StrictChartNoetherian
import Langlands.Correspondence.Laumon.ConstantFamilyOpenRestriction
import Mathlib.AlgebraicGeometry.PullbackCarrier
import WeilConjectures.AlgebraicGeometry.Curve.GenericModelAux
import WeilConjectures.TraceFormula.Specialization.FiniteSupportConservative

/-!
# Finite support for the vanishing cycles of a constant family

On a proper integral curve the complement of a nonempty open has a finite scheme structure.
After base change this finite subscheme can support the vanishing cycles. The cone then
vanishes if its pushforward to the special trait point vanishes.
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

/-- The nonempty open of a proper integral curve has a closed complement finite over the base
field, with the reduced induced scheme structure. -/
theorem exists_finite_complement_of_isOpenImmersion {k : Type u} [Field k]
    {Y U : Scheme.{u}} (p : Y ⟶ Spec (.of k)) [IsProper p] [IsIntegral Y]
    (hd : topologicalKrullDim Y ≤ 1) (j : U ⟶ Y) [IsOpenImmersion j] [Nonempty U] :
    ∃ (T : Scheme.{u}) (t : T ⟶ Y), IsFinite (t ≫ p) ∧
      Set.range t.base = (Set.range j.base)ᶜ := by
  have : IsNoetherian Y := isNoetherian_of_locallyOfFiniteType p
  have hU := j.isOpenEmbedding.isOpen_range
  have hT := finite_compl_of_dense_of_topologicalKrullDim_le_one hd
    (hU.dense (Set.range_nonempty j.base)) hU
  let C : TopologicalSpace.Closeds Y := ⟨_, hU.isClosed_compl⟩
  let I := Scheme.IdealSheafData.vanishingIdeal C
  have hr : Set.range I.subschemeι.base = (Set.range j.base)ᶜ := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have hqf : LocallyQuasiFinite (I.subschemeι ≫ p) := by
    refine .of_finite_preimage_singleton _ fun b ↦ ?_
    have ht : (Set.univ : Set I.subscheme).Finite := by
      refine Set.Finite.of_finite_image ?_ I.subschemeι.isClosedEmbedding.injective.injOn
      rw [Set.image_univ]
      rwa [hr]
    exact ht.subset (Set.subset_univ _)
  exact ⟨_, I.subschemeι, IsFinite.of_isProper_of_locallyQuasiFinite _, hr⟩

/-- The range of the first projection in a Cartesian square is the preimage of the range
of the morphism on the opposite side. -/
theorem range_base_of_isPullback {P X Y S : Scheme.{u}} {a : P ⟶ X} {b : P ⟶ Y}
    {f : X ⟶ S} {g : Y ⟶ S} (h : IsPullback a b f g) :
    Set.range a.base = f.base ⁻¹' Set.range g.base := by
  have hr : Set.range h.isoPullback.hom.base = Set.univ :=
    h.isoPullback.hom.homeomorph.surjective.range_eq
  rw [← h.isoPullback_hom_fst, Scheme.Hom.comp_base, TopCat.coe_comp,
    Set.range_comp, hr, Set.image_univ]
  exact Scheme.Pullback.range_fst f g

variable {κ : Type u} [Field κ] [Finite κ]
  {A : Type u} [CommRing A] {ι : A →+* endStrictRing κ} {X : Scheme.{u}}
  {f : X ⟶ Spec (.of A)}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- With bounded constructible input, the specialization cone of a finite-type strict chart
is bounded constructible for rational ℓ-adic coefficients. -/
theorem boundedConstructible_chartVanishingCycles_padicAlgCl (ℓ : ℕ) [Fact ℓ.Prime]
    (hℓ : ringChar κ ≠ ℓ) [LocallyOfFiniteType (strictChartStructure ι f)]
    [QuasiCompact (strictChartStructure ι f)]
    (K : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (strictChart ι f))))
    (hK : boundedConstructible _ K) :
    boundedConstructible (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (strictChartSpecial ι f))
      (chartVanishingCycles (Profinite.padicAlgClRingObj ℓ) f K) := by
  let Λ := Profinite.padicAlgClRingObj ℓ
  let M := traitNearbyModel ι f
  have : IsNoetherian (strictChartSpecial ι f) := isNoetherian_strictChartSpecial ι f
  have h₁ := boundedConstructible_leftDerivedUpperStar_obj_of_scheme Λ M.i K hK
  have h₂ := strictNearbyCyclesBoundedConstructible ℓ κ hℓ A ι X f K hK
  exact ObjectProperty.ext_of_isTriangulatedClosed₃ _ (chartVanishingTriangle Λ f K)
    (chosenCoconeTriangle_distinguished (chartSpecialization Λ f K)) h₁ h₂

end Langlands.Henniart.Laumon
