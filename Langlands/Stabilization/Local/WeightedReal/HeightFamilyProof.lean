import Langlands.Stabilization.Local.WeightedReal.HeightFamily
import Langlands.Endoscopy.Weighted.WeightHullProof
import Langlands.LinearAlgebra.GMFamilyInducedValues
import Langlands.LinearAlgebra.GMFamiliesFaces
import Langlands.LinearAlgebra.GMFamilyRootGeometry

/-! # The real weights as values at zero of the induced height families

The negatives of the heights of a chamber family, extended by `0`, form a
positive orthogonal set (the heights themselves form an orthogonal set); on
the chambers of a Levi space `b ⊆ a`, the family induced from the
exponential family of `a` is the exponential family of the projected heights;
and `weightHull` identifies its value at zero with the hull volume. -/

noncomputable section

open Classical CategoryTheory AlgebraicGeometry MeasureTheory Filter
open Langlands.GroupScheme Langlands.GMFamily Langlands.Endoscopy.Weighted

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

section Heights

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E}

/-- Heights `K_S ∈ 𝔞_b^G` on the chambers `S` of `b`, included in `b` and
extended by `0` to the other sets of roots. -/
def chamberExtension {b : Submodule ℝ E} (K : parabolics R b → relativeSpace R b)
    (S : Finset E) : b :=
  if h : S ∈ parabolics R b then Submodule.inclusion inf_le_left (K ⟨S, h⟩) else 0

lemma chamberExtension_coe {b : Submodule ℝ E} (K : parabolics R b → relativeSpace R b)
    (S : Finset E) (hS : S ∈ parabolics R b) :
    (chamberExtension K S : E) = K ⟨S, hS⟩ := by
  unfold chamberExtension
  split_ifs
  rfl

/-- Chamber heights whose differences along adjacent chambers are nonnegative
multiples of the common simple root give a positive orthogonal set after a sign
change, and an orthogonal set. -/
lemma orthogonal_chamberExtension {b : Submodule ℝ E} (K : parabolics R b → relativeSpace R b)
    (hK : ∀ (S T : parabolics R b) (v : b), IsAdjacentAlong R b S.val T.val v →
      ∃ r : ℝ, 0 ≤ r ∧ Submodule.inclusion inf_le_left (K T - K S) = r • v) :
    IsPositiveOrthogonalSet R b (-chamberExtension K) ∧
      IsOrthogonalHeights R b (chamberExtension K) := by
  have hdiff : ∀ S (hS : S ∈ parabolics R b) S' (hS' : S' ∈ parabolics R b),
      chamberExtension K S' - chamberExtension K S =
        Submodule.inclusion inf_le_left (K ⟨S', hS'⟩ - K ⟨S, hS⟩) := by
    intro S hS S' hS'
    apply Subtype.ext
    rw [Submodule.coe_sub, chamberExtension_coe K S hS, chamberExtension_coe K S' hS']
    rfl
  constructor
  · intro S hS S' hS' v hv
    obtain ⟨r, hr, h⟩ := hK ⟨S, hS⟩ ⟨S', hS'⟩ v hv
    refine ⟨r, hr, ?_⟩
    rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, hdiff S hS S' hS', h]
  · intro S hS S' hS' v hv
    obtain ⟨r, _, h⟩ := hK ⟨S, hS⟩ ⟨S', hS'⟩ v hv
    refine ⟨-r, ?_⟩
    rw [← neg_sub, hdiff S hS S' hS', h, neg_smul]

/-- `weightHull` for chamber heights: the value at zero of their exponential
family is the volume of the hull of the negative heights. -/
lemma twistedWeight_chamberExtension [MeasurableSpace E] [BorelSpace E]
    {b : Submodule ℝ E} (hR : IsRootSet R) (hb : IsLeviSpace R b)
    (K : parabolics R b → relativeSpace R b)
    (hK : ∀ (S T : parabolics R b) (v : b), IsAdjacentAlong R b S.val T.val v →
      ∃ r : ℝ, 0 ≤ r ∧ Submodule.inclusion inf_le_left (K T - K S) = r • v) :
    twistedWeight R b (chamberExtension K) = (arthurWeight volume (fun S => -K S) : ℂ) := by
  rw [weightHull.{0} R b hR hb _ (orthogonal_chamberExtension K hK).1]
  have hm : ‹MeasurableSpace E› = borel E := BorelSpace.measurable_eq
  subst hm
  have hf : (fun P : parabolics R b =>
      (relativeSpace R b).orthogonalProjectionOnto ((-chamberExtension K P.val : b) : E)) =
      fun S => -K S := by
    funext P
    rw [Submodule.coe_neg, chamberExtension_coe K P.val P.2]
    change (relativeSpace R b).orthogonalProjectionOnto ((-K P : relativeSpace R b) : E) = -K P
    exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self _
  unfold projectedWeight
  rw [hf]

/-- On a chamber `Q` of `b ⊆ a`, the family induced from the exponential family
of heights `H` on `a` is the exponential family of heights `K` on `b`, when
`K_Q` is the projection of `H_S` for the chambers `S ⊇ Q` of `a`. -/
lemma inducedFamily_heightFamily_eq (hR : IsRootSet R) {a b : Submodule ℝ E} (hba : b ≤ a)
    {H : Finset E → a} (hH : IsFamily R a (heightFamily a H))
    (K : parabolics R b → relativeSpace R b)
    (hK : ∀ (Q : parabolics R b) (S : parabolics R a), Q.val ⊆ S.val →
      (K Q : E) = b.starProjection (H S.val : E))
    (Q : Finset E) (hQ : Q ∈ parabolics R b) (Λ : StrongDual ℝ b) :
    inducedFamily R b a (heightFamily a H) Q Λ = heightFamily b (chamberExtension K) Q Λ := by
  obtain ⟨S, hS, hQS⟩ := exists_fine_parabolic_extension hba hQ
  rw [inducedFamily_eq_of_extension hR hba hH hQ hS hQS]
  have hp : b.orthogonalProjectionOnto (H S : E) = chamberExtension K Q := by
    apply Subtype.ext
    rw [chamberExtension_coe K Q hQ, hK ⟨Q, hQ⟩ ⟨S, hS⟩ hQS, Submodule.starProjection_apply]
  simp only [heightFamily, extendParam, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, hp]

/-- The value at zero of the induced family is the weight of the heights `K`. -/
lemma familyZeroValue_inducedFamily_heightFamily (hR : IsRootSet R) {a b : Submodule ℝ E}
    (hba : b ≤ a) {H : Finset E → a} (hH : IsFamily R a (heightFamily a H))
    (K : parabolics R b → relativeSpace R b)
    (hK : ∀ (Q : parabolics R b) (S : parabolics R a), Q.val ⊆ S.val →
      (K Q : E) = b.starProjection (H S.val : E)) :
    familyZeroValue R b (inducedFamily R b a (heightFamily a H)) =
      twistedWeight R b (chamberExtension K) := by
  rw [twistedWeight_eq_familyZeroValue]
  unfold familyZeroValue
  congr 1
  funext Λ
  unfold cM
  refine Finset.sum_congr rfl fun Q hQ => ?_
  rw [inducedFamily_heightFamily_eq hR hba hH K hK Q hQ Λ]

end Heights

/-- **The weights as values at zero of the induced height families.** -/
theorem heightFamilyZeroValue {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G}
    {τ : M ≅ M} {D : LeviChart θ τ} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {R : Finset E}
    {a : Submodule ℝ E} (X : RealJData D R a) : HeightFamilyStatement X := by
  intro hc g
  have hR := X.A.roots
  have ha := X.A.flat
  have hpos : ∀ (S T : parabolics R a) (v : a), IsAdjacentAlong R a S.val T.val v →
      ∃ r : ℝ, 0 ≤ r ∧
        Submodule.inclusion inf_le_left (X.A.height T g - X.A.height S g) = r • v :=
    fun S T v h => X.A.positive g S T v h
  have hv : X.heightFamilyAt g = heightFamily a (chamberExtension fun S => X.A.height S g) :=
    rfl
  have hfam : IsFamily R a (X.heightFamilyAt g) := by
    rw [hv]
    exact isFamily_heightFamily_of_orthogonalHeights R a
      (orthogonal_chamberExtension _ hpos).2
  refine ⟨hfam, fun L => ?_⟩
  rw [hv] at hfam ⊢
  have hLa := ((mem_leviSpaces_iff hR ha L.val).mp L.prop).1
  unfold RealJData.weight
  split_ifs with h
  · obtain ⟨L, hL⟩ := L
    dsimp only at h hLa ⊢
    subst h
    rw [familyZeroValue_inducedFamily_heightFamily hR hLa hfam (fun S => X.A.height S g),
      twistedWeight_chamberExtension hR ha _ hpos]
    intro Q S hQS
    have hQ : Q = S :=
      Subtype.ext (parabolic_eq_of_subset hR Q.2 (parabolics_subset_faces _ _ S.2) hQS)
    subst hQ
    rw [chamberExtension_coe _ Q.val Q.2]
    exact (Submodule.starProjection_eq_self_iff.mpr
      (Submodule.mem_inf.mp (X.A.height Q g).2).1).symm
  · rw [familyZeroValue_inducedFamily_heightFamily hR hLa hfam
        (fun Q => (X.larger L).A.height Q g),
      twistedWeight_chamberExtension (X.larger L).A.roots (X.larger L).A.flat _
        (fun S T v hST => (X.larger L).A.positive g S T v hST)]
    intro Q S hQS
    rw [hc L h Q S hQS g, chamberExtension_coe _ S.val S.2]

end Langlands.Stabilization.Local.WeightedReal
