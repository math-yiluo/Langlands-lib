import Langlands.Endoscopy.GenericIntertwining.FrameScalars
import Langlands.Endoscopy.GenericIntertwining.PadicArthurInversionsProof

/-! # Opposite factors and additivity on signed classical chambers -/

noncomputable section
open scoped Classical Pointwise
namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight Aubert.General ArthurNormalization
open CoTempered.WeylInversions (move)

namespace ArthurNormalization

variable {kind : Kind} {n : ℕ} {k : Type*} [Field k] {G : Type*} [Group G]
    {U : Frame kind n k G} {L : Levi kind n} {H : Subgroup G} {β : Weight n}

/-- A nilradical read either in standard position or after transport by
an actual group element with the indicated signed matrix. -/
def SignedChamber (U : Frame kind n k G) (L : Levi kind n) (H : Subgroup G) : Prop :=
  (L.Standard ∧ nilradicalWeights U L H = positiveWeights L) ∨
  ∃ (g : G) (a : Signed n) (M : Levi kind n), U.read g = matrix kind k a ∧
    L.Relative M a ∧ M.Standard ∧
    nilradicalWeights U M (conjugateSubgroup g H) = positiveWeights M

private theorem nonzero_restriction (h : β ∈ nilradicalWeights U L H) :
    β ≠ 0 ∧ ∃ r ∈ coroots kind n, restrict L r = β := by
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h
  obtain ⟨hr, y, hy, _, hp⟩ := Finset.mem_filter.mp hr
  exact ⟨fun he => hp.ne' ((restrict_eval r y hy).symm.trans (congrFun he y)), r, hr, rfl⟩

private theorem standard_complement (hL : L.Standard) (hne : β ≠ 0)
    (hr : ∃ r ∈ coroots kind n, restrict L r = β) :
    β ∉ positiveWeights L ↔ -β ∈ positiveWeights L := by
  constructor
  · intro h
    obtain ⟨r, hr, rfl⟩ := hr
    rcases Finset.mem_union.mp hr with hr | hr
    · exact (h (Finset.mem_erase.mpr ⟨hne, Finset.mem_image.mpr ⟨r, hr, rfl⟩⟩)).elim
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_erase.mpr ⟨neg_ne_zero.mpr hne,
      Finset.mem_image.mpr ⟨s, hs, by rw [map_neg, neg_neg]⟩⟩
  · intro h hm
    exact Finset.disjoint_left.mp (ClassicalWeight.disjoint hL) hm (Finset.mem_neg'.mpr h)

/-- Every nonzero restricted coroot occurs with exactly one sign. -/
theorem SignedChamber.complement (c : SignedChamber U L H) (hu : U.Faithful)
    (hne : β ≠ 0) (hr : ∃ r ∈ coroots kind n, restrict L r = β) :
    β ∉ nilradicalWeights U L H ↔ -β ∈ nilradicalWeights U L H := by
  rcases c with ⟨hL, h⟩ | ⟨g, a, M, hg, ha, hM, h⟩
  · rw [h]
    exact standard_complement hL hne hr
  rw [← mem_nilradicalWeights_conjugate hu hg ha H β,
      ← mem_nilradicalWeights_conjugate hu hg ha H (-β), h]
  change weightTransport a β ∉ positiveWeights M ↔ -(weightTransport a β) ∈ positiveWeights M
  apply standard_complement hM ((weightTransport a).injective.ne hne)
  obtain ⟨r, hr, rfl⟩ := hr
  exact ⟨a.act r, Coroot.act_mem_union ha.1 hr, (weightTransport_restrict a
    (center_iff ha (Function.LeftInverse.injective (Signed.inverse_act_act a)) a.dotProduct_act) r).symm⟩

private theorem exchange {J : Subgroup G} (hu : U.Faithful)
    (c : SignedChamber U L H) (d : SignedChamber U L J)
    (h : β ∈ nilradicalWeights U L H \ nilradicalWeights U L J) :
    -β ∈ nilradicalWeights U L J \ nilradicalWeights U L H := by
  obtain ⟨hβ, hn⟩ := Finset.mem_sdiff.mp h
  obtain ⟨h0, hr⟩ := nonzero_restriction hβ
  exact Finset.mem_sdiff.mpr ⟨(d.complement hu h0 hr).mp hn,
    fun hneg => (c.complement hu h0 hr).mpr hneg hβ⟩

/-- If all weights positive at both endpoints stay positive, the weights
lost along the two steps partition those lost over the entire path. -/
theorem SignedChamber.product {J T : Subgroup G} (hu : U.Faithful)
    (c : SignedChamber U L H) (d : SignedChamber U L J) (e : SignedChamber U L T)
    (h : nilradicalWeights U L H ∩ nilradicalWeights U L T ⊆ nilradicalWeights U L J)
    (f : Weight n → ℂ) :
    (∏ β ∈ nilradicalWeights U L H \ nilradicalWeights U L T, f β) =
      (∏ β ∈ nilradicalWeights U L J \ nilradicalWeights U L T, f β) *
      ∏ β ∈ nilradicalWeights U L H \ nilradicalWeights U L J, f β := by
  rw [← Finset.prod_union (Finset.disjoint_left.mpr fun _ h₁ h₂ =>
    (Finset.mem_sdiff.mp h₂).2 (Finset.mem_sdiff.mp h₁).1)]
  apply Finset.prod_congr _ fun _ _ => rfl
  ext β
  simp only [Finset.mem_sdiff, Finset.mem_union]
  constructor
  · rintro ⟨h₁, h₂⟩
    by_cases hj : β ∈ nilradicalWeights U L J
    · exact Or.inl ⟨hj, h₂⟩
    · exact Or.inr ⟨h₁, hj⟩
  · rintro (⟨hj, ht⟩ | ⟨hh, hj⟩)
    · refine ⟨?_, ht⟩
      by_contra hh
      obtain ⟨h0, hr⟩ := nonzero_restriction hj
      exact (d.complement hu h0 hr).mpr (h (Finset.mem_inter.mpr
        ⟨(c.complement hu h0 hr).mp hh, (e.complement hu h0 hr).mp ht⟩)) hj
    · exact ⟨hh, fun ht => hj (h (Finset.mem_inter.mpr ⟨hh, ht⟩))⟩

end ArthurNormalization

namespace PairAssembly.WeylWeights

open Langlands.LocalFactor.CommonClosure InversionProduct SignedPermutation ClassicalTable
universe u v

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F} {m : ℕ}
    {G : Type*} [Group G] [TopologicalSpace G] {D P : Parabolic G}
    {w : Lift D P} {x : PairAssembly.{u,v} F E m} {d : Direction m} {l : List (Root m)}
    {k : Type*} [Field k] {ι : Type*} [Fintype ι] {η : Type*}
    (W : x.WeylWeights w d l k ι η)

/-- The target pullback is a signed chamber for the original frame. -/
theorem pullback_chamber [NonarchimedeanGroup G] : SignedChamber W.frame W.L w.pullback.P := by
  have he : conjugateSubgroup w.rep w.pullback.P = P.P := by
    ext b
    change b ∈ conjugateSubgroup w.rep (conjugateSubgroup w.rep⁻¹ P.P) ↔ _
    simp [mul_assoc]
  exact Or.inr ⟨w.rep, W.a, W.M, W.matrix_eq, W.relative, W.standard, he.symm ▸ W.target_weights⟩

theorem opposite_of_signed {Q R : LeviParabolic D.M}
    (c : SignedChamber W.frame W.L Q.P) (e : SignedChamber W.frame W.L R.P) :
    W.OppositeWeights Q R := by
  intro β
  exact ⟨exchange W.faithful c e, fun h => by simpa only [neg_neg] using exchange W.faithful e c h⟩

theorem normalizer_between {Q R T : LeviParabolic D.M}
    (hQ : Q ∈ parabolicsWithLevi W.std D.M) (hR : R ∈ parabolicsWithLevi W.std D.M)
    (hT : T ∈ parabolicsWithLevi W.std D.M) (c : SignedChamber W.frame W.L Q.P)
    (b : SignedChamber W.frame W.L R.P) (e : SignedChamber W.frame W.L T.P)
    (h : nilradicalWeights W.frame W.L Q.P ∩ nilradicalWeights W.frame W.L T.P ⊆
      nilradicalWeights W.frame W.L R.P) (z : ℂ) :
    W.normalizer z Q T = W.normalizer z R T * W.normalizer z Q R := by
  unfold normalizer
  rw [normalizingFactor_frameWeightData W.partition _ _ _ _ _ hQ hT,
    normalizingFactor_frameWeightData W.partition _ _ _ _ _ hR hT,
    normalizingFactor_frameWeightData W.partition _ _ _ _ _ hQ hR]
  exact SignedChamber.product W.faithful c b e h _

/-- Pair the reverse factor with the forward factor using the negative
weight and the negative exponent, with no division by either scalar. -/
theorem paired_product {Q R : LeviParabolic D.M}
    (hQ : Q ∈ parabolicsWithLevi W.std D.M) (hR : R ∈ parabolicsWithLevi W.std D.M)
    (h : W.OppositeWeights Q R) (z : ℂ) :
    W.normalizer z R Q * W.normalizer z Q R =
      ∏ β ∈ nilradicalWeights W.frame W.L Q.P \ nilradicalWeights W.frame W.L R.P,
        rankOneFactor W.constants.conventions (W.pair (-β)) (W.cont (-β))
          (-blockExponent W.wt β (W.twist z)) *
        rankOneFactor W.constants.conventions (W.pair β) (W.cont β)
          (blockExponent W.wt β (W.twist z)) := by
  unfold normalizer
  rw [normalizingFactor_frameWeightData W.partition _ _ _ _ _ hQ hR,
    normalizingFactor_frameWeightData W.partition _ _ _ _ _ hR hQ, Finset.prod_mul_distrib]
  apply congrArg (· * _)
  symm
  refine Finset.prod_equiv (Equiv.neg _) h ?_
  intro β _
  simp only [Equiv.neg_apply, blockExponent, Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib]

end PairAssembly.WeylWeights
end Langlands.Endoscopy.GenericIntertwining
