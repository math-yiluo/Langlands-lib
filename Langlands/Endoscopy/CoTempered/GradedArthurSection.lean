import Langlands.Endoscopy.CoTempered.ArthurPacketValue
import Langlands.Endoscopy.CoTempered.ArthurMultipliersProof
import Langlands.Endoscopy.CoTempered.LiteralInverseProof

/-! # The two-grade Arthur section of the maximal line -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining MaximalReflection MeasureTheory Filter _root_.Topology
open Parameter Parameter.LocalKind Langlands.Endoscopy.LocalFactor ReflectionAdjoint
open Langlands.LocalFactor CommonClosure CommonClosureSpectral CommonClosureWeilDeligne
open NonabelianSystem.DeligneHenniart ClassicalReflection

universe u g r
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
  {ψ : AdditiveCharacter F (baseExtension F)}
  (μ : SelfDualMeasure F (baseExtension F) ψ) (C : ArthurBlock F)

namespace GradedSection

/-- The grade-one and grade-two shifts of the factor variable `t`. -/
def L (z t : ℂ) : ℂ := gradeL C.mixed (t + z) * gradeL C.pureGrade (t + 2 * z)

def epsilon (z t : ℂ) : ℂ :=
  gradeEpsilon μ C.mixed (t + z) * gradeEpsilon μ C.pureGrade (t + 2 * z)

private def euler (X : BaseGrade F) : ReciprocalEntire :=
  spectralReciprocal (WeilDeligne.kernelOperator X.pair (inertia F (baseExtension F))
    (parameterFrobenius F (baseExtension F)).val) _ (card_gt_one F (baseExtension F))

private def doubleArgument (E : ReciprocalEntire) : ReciprocalEntire where
  denominator z := E.denominator (2 * z)
  entire := E.entire.comp (show Differentiable ℂ (fun z : ℂ => 2 * z) by fun_prop)
  nonzero := by
    obtain ⟨z,hz⟩ := E.nonzero
    exact ⟨z / 2, by simpa only [mul_div_cancel₀ z two_ne_zero] using hz⟩

private def denominator (t : ℂ) : ReciprocalEntire :=
  ((euler C.mixed).shift t).mul (doubleArgument ((euler C.pureGrade).shift t))

private theorem regular_iff (z t : ℂ) :
    L C z t ≠ 0 ↔ (denominator C t).denominator z ≠ 0 := by
  change ((euler C.mixed).denominator (t + z))⁻¹ * ((euler C.pureGrade).denominator
    (t + 2 * z))⁻¹ ≠ 0 ↔ _
  simp only [denominator, ReciprocalEntire.denominator_mul, doubleArgument,
    ReciprocalEntire.denominator_shift, add_comm t, ← mul_inv]
  simp [and_comm]

/-- The part of the right half-plane where both Euler values are regular. -/
def region (d : ℝ) : Set ℂ := {z | d < z.re ∧ L C z 0 ≠ 0 ∧ L C z 1 ≠ 0}

theorem region_open (d : ℝ) : IsOpen (region C d) := by
  simp only [region, regular_iff, Set.ofPred_and]
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_ne_fun (denominator C 0).entire.continuous continuous_const).inter
      (isOpen_ne_fun (denominator C 1).entire.continuous continuous_const))

theorem overlap (c d : ℝ) : ({z : ℂ | c < z.re} ∩ region C d).Nonempty := by
  let z : ℂ := (max c d : ℝ) + 1
  have hz : max c d < z.re := by
    simpa only [z, Complex.add_re, Complex.ofReal_re, Complex.one_re] using lt_add_one (max c d)
  have hr : ∀ᶠ s in 𝓝[≠] z, max c d < s.re :=
    mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz)
  obtain ⟨s,hs,h₀,h₁⟩ := (hr.and (((denominator C 0).denominator_eventually_ne_zero z).and
    ((denominator C 1).denominator_eventually_ne_zero z))).exists
  exact ⟨s, (max_lt_iff.mp hs).1, (max_lt_iff.mp hs).2,
    (regular_iff C s 0).mpr h₀, (regular_iff C s 1).mpr h₁⟩

theorem epsilon_ne_zero (z t : ℂ) : epsilon μ C z t ≠ 0 :=
  mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)

private def gamma (X : BaseGrade F) (z : ℂ) : ℂ :=
  gradeEpsilon μ X z * gradeL X (1 + z) / gradeL X z

theorem factor (z : ℂ) :
    arthurGamma (L C z) (epsilon μ C z) 0 / epsilon μ C z (1 / 2) =
      arthurSameLevi μ C.X C.Y C.T z := by
  have h : twoGrades μ C.X C.Y C.T z = gamma μ C.mixed z * gamma μ C.pureGrade (2 * z) := by
    change gamma μ C.mixed ((↑(1 : ℕ) : ℂ) * z) * gamma μ C.pureGrade (2 * z) = _
    rw [Nat.cast_one, one_mul]
  unfold arthurSameLevi
  rw [h]
  apply congrArg₂ (· / ·)
  · simp only [arthurGamma, L, epsilon, gamma, add_zero, zero_add, div_mul_div_comm]
    rw [mul_mul_mul_comm]
  · rfl

end GradedSection

namespace Series
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {K : OpenSubgroup G} (A : Series.{g,r,0} ℂ K)
  (w : Lift A.D A.D) [MeasurableSpace w.domain] [BorelSpace w.domain]
  [ms : MeasurableSpace (WeylQuotient A.D.N w.pullback.N 1)]
  [BorelSpace (WeylQuotient A.D.N w.pullback.N 1)]
  (ρ : Measure w.domain) (a : A.D.M → ℝ) (ha : Continuous a)
  (hm : ∀ m n, a (m * n) = a m + a n)

include ha hm in
omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
private theorem height_value (p₁ : A.D.P) (k : K) :
    a (A.D.split.projection (A.iwasawa (p₁.val * k.val)).choose) =
      a (A.D.split.projection p₁) := by
  let b := fun q => a (A.D.split.projection q)
  have hadd (x y : A.D.P) : b (x * y) = b x + b y := by simp only [b, map_mul, hm]
  let J := K.toSubgroup.comap A.D.P.subtype
  have hc : IsCompact (J : Set A.D.P) :=
    A.closed.isClosedEmbedding_subtypeVal.isCompact_preimage A.compact
  obtain ⟨m,hmJ,hmax⟩ := hc.exists_isMaxOn ⟨1, J.one_mem⟩ (ha.comp A.projection).continuousOn
  have le (x y : A.D.P) (hy : x⁻¹ * y ∈ J) : b y ≤ b x := by
    have h : b (m * (x⁻¹ * y)) ≤ b m := hmax (J.mul_mem hmJ hy)
    rw [hadd] at h
    have h' := add_le_add_right ((add_le_iff_nonpos_right _).mp h) (b x)
    rwa [← hadd, mul_inv_cancel_left, add_zero] at h'
  let y := (A.iwasawa (p₁.val * k.val)).choose
  obtain ⟨l,hl⟩ := (A.iwasawa (p₁.val * k.val)).choose_spec
  have h : p₁⁻¹ * y ∈ J := by
    change p₁.val⁻¹ * y.val ∈ K
    rw [show p₁.val⁻¹ * y.val = k.val * l.val⁻¹ from
      inv_mul_eq_iff_eq_mul.mpr (by rw [← mul_assoc]; exact eq_mul_inv_iff_mul_eq.mpr hl.symm)]
    exact K.mul_mem k.property (K.inv_mem l.property)
  exact le_antisymm (le p₁ y h) (le y p₁ (by simpa only [mul_inv_rev, inv_inv] using J.inv_mem h))

/-- The Arthur section on the given series, with measure pulled back
from the Weyl quotient and both grades twisted by the line variable. -/
def gradedSection (d : ℝ) : ArthurSection A.D w.pullback where
  K := K.toSubgroup
  compact := A.compact
  openK := K.isOpen
  iwasawa := A.iwasawa
  direction := a
  continuous := ha
  add := hm
  height x := a (A.D.split.projection (A.iwasawa x).choose)
  value := A.height_value a ha hm
  measurable := ms
  μ := LiteralInverse.sameMeasure w ρ
  L := GradedSection.L C
  epsilon := GradedSection.epsilon μ C
  region := GradedSection.region C d
  nonempty := (GradedSection.overlap C d d).mono Set.inter_subset_right
  isOpen := GradedSection.region_open C d
  nonsingular z h := ⟨h.2.1, h.2.2, GradedSection.epsilon_ne_zero μ C z _,
    GradedSection.epsilon_ne_zero μ C z _⟩

omit [LocallyCompactSpace G] in
theorem matches_gradedSection (I : InversionFields ψ) (h : IsLine A.family a) (c d : ℝ) :
    A.MatchesArthur w ρ (A.gradedSection μ C w ρ a ha hm d)
      (C.multiplier μ I) (C.left μ I) {z | c < z.re} := by
  have hh := arthurMultipliers μ C.X C.Y C.T I
  refine ⟨rfl,h,LiteralInverse.same_preserves w ρ,GradedSection.overlap C c d,?_,hh.2.1⟩
  intro z _
  exact (hh.1 z).trans (congrArg (C.left μ I z * ·) (GradedSection.factor μ C z).symm)

end Series
end Langlands.Endoscopy.CoTempered.MainDiagram
