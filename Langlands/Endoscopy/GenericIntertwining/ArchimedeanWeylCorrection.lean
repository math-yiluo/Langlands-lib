import Langlands.Endoscopy.GenericIntertwining.ArchimedeanComponentLevi
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWeylReflection

/-! Recovering the zero-Levi correction from the action on the split parts. -/
noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component
open Langlands.RealReductive
universe u v w d
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type w} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {S : RealReductiveGroup A H} {R : RealReductiveGroup A G} {c : Component H G}
  {P Q : ParabolicPair S} (w : WeylLift P Q)

namespace Realized
variable (r : c.Realized S R)
  (hp : c.ε ∈ (r.inclusion.ambient P).parabolicSubgroup)
  (hq : c.ε ∈ (r.inclusion.ambient Q).parabolicSubgroup)

omit [IsTopologicalGroup G] in
theorem inc_correction : c.inc (w.rep⁻¹ * c.τ w.rep) =
    (c.inc w.rep)⁻¹ * c.ε * c.inc w.rep * c.ε := by
  rw [map_mul, map_inv, c.conj, ← mul_assoc, ← mul_assoc]

/-- For a compact representative, commuting on the source split part
suffices even when the reflection acts nontrivially on that part. -/
def reflectionOfCompact (hk : w.rep ∈ S.maximalCompact)
    (hc : ∀ X ∈ P.splitPart, R.ad c.ε (S.ad w.rep X) = S.ad w.rep (R.ad c.ε X)) :
    WeylReflection c w where
  source := r.selfOuter P hp
  target := r.selfOuter Q hq
  m := ⟨w.rep⁻¹ * c.τ w.rep, by
    apply (r.inclusion.mem_zeroLevi P _).mp
    change c.inc _ ∈ _
    rw [inc_correction]
    have hi : c.inc w.rep ∈ R.maximalCompact := (r.inclusion.mem_compact _).mpr hk
    apply (r.inclusion.ambient P).mem_zeroLeviSubgroup_of_mem_inducing
      (R.maximalCompact.mul_mem (R.maximalCompact.mul_mem
        (R.maximalCompact.mul_mem (R.maximalCompact.inv_mem hi) r.compact) hi) r.compact)
    apply (r.inclusion.ambient P).leviSubgroup_le_inducingSubgroup
    rw [ParabolicPair.mem_leviSubgroup]
    intro X hX
    have ha : R.ad (c.inc w.rep) = S.ad w.rep := r.inclusion.ad_inc _
    have he : R.ad c.ε X ∈ P.splitPart := (r.inclusion.ambient P).ad_mem_splitPart r.compact hp hX
    rw [R.ad_mul, R.ad_mul, R.ad_mul, ha, hc _ he, ← R.ad_mul c.ε c.ε, c.square,
      R.ad_one, ← ha, ← R.ad_mul, inv_mul_cancel, R.ad_one]⟩
  rep := (mul_inv_cancel_left _ _).symm

/-- An equivalent check for a compact representative uses only the pullback
of the target reflection, with no choice of a correcting element. -/
def reflectionOfLevi (hk : w.rep ∈ S.maximalCompact)
    (hc : (c.inc w.rep)⁻¹ * c.ε * c.inc w.rep ∈ r.fullLevi P hp) :
    WeylReflection c w where
  source := r.selfOuter P hp
  target := r.selfOuter Q hq
  m := ⟨w.rep⁻¹ * c.τ w.rep, by
    apply P.mem_zeroLeviSubgroup_of_mem_inducing
    · apply (r.inclusion.mem_compact _).mp
      change c.inc _ ∈ _
      rw [inc_correction]
      have hi : c.inc w.rep ∈ R.maximalCompact := (r.inclusion.mem_compact _).mpr hk
      exact R.maximalCompact.mul_mem (R.maximalCompact.mul_mem
        (R.maximalCompact.mul_mem (R.maximalCompact.inv_mem hi) r.compact) hi) r.compact
    · apply P.leviSubgroup_le_inducingSubgroup
      apply (c.enlarge_preimage _ (r.stable_levi P hp) _).mp
      rw [inc_correction]
      exact (r.fullLevi P hp).mul_mem hc (c.enlarge_reflection _ _)⟩
  rep := (mul_inv_cancel_left _ _).symm

private theorem fixed_zero {P : ParabolicPair S} (h : ∀ X ∈ P.splitPart, R.ad c.ε X = X) :
    c.ε ∈ (r.inclusion.ambient P).zeroLeviSubgroup := by
  apply (r.inclusion.ambient P).mem_zeroLeviSubgroup_of_mem_inducing r.compact
  apply (r.inclusion.ambient P).leviSubgroup_le_inducingSubgroup
  exact (ParabolicPair.mem_leviSubgroup _).mpr h

/-- There is no compactness restriction on the representative if both split
parts are fixed pointwise by the reflection. -/
def reflectionOfFixed (hw : P.splitPart.map (S.ad w.rep) = Q.splitPart)
    (hP : ∀ X ∈ P.splitPart, R.ad c.ε X = X) (hQ : ∀ X ∈ Q.splitPart, R.ad c.ε X = X) :
    WeylReflection c w where
  source := r.selfOuter P hp
  target := r.selfOuter Q hq
  m := ⟨w.rep⁻¹ * c.τ w.rep, by
    apply (r.inclusion.mem_zeroLevi P _).mp
    change c.inc _ ∈ _
    rw [inc_correction]
    apply (r.inclusion.ambient P).zeroLeviSubgroup.mul_mem _ (r.fixed_zero hP)
    have ha : R.ad (c.inc w.rep) = S.ad w.rep := r.inclusion.ad_inc _
    rw [← ha] at hw
    apply (WeylLift.conj_mem_zeroLevi_iff (P := r.inclusion.ambient P)
      (Q := r.inclusion.ambient Q) (c.inc w.rep) hw _).mp
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right]
    exact r.fixed_zero hQ⟩
  rep := (mul_inv_cancel_left _ _).symm

end Realized

namespace WeylReflection
variable {w} (t : WeylReflection c w)
omit [IsTopologicalGroup G] in
theorem pull_epsilon :
    (c.inc w.rep)⁻¹ * c.ε * c.inc w.rep = c.ε * c.inc (t.m⁻¹ : P.zeroLeviSubgroup) := by
  have hm : c.inc (t.m : H) = (c.inc w.rep)⁻¹ * c.ε * c.inc w.rep * c.ε := by
    simpa only [t.rep, inv_mul_cancel_left] using Realized.inc_correction (c := c) w
  rw [← t.correction, t.source.conjM, ← c.mul_ε, hm, mul_assoc _ c.ε c.ε, c.square, mul_one]

end WeylReflection
end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component
