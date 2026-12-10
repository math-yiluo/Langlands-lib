import Langlands.Representation.Archimedean.CoverMinimalSchwartzSplitGrowth
import Langlands.Representation.Archimedean.CoverSchwartzCompactSupportBounds

/-! # Derivative bounds for normalized split averages -/

set_option autoImplicit false

noncomputable section

open Langlands.Archimedean Langlands.LinearLieGroup Langlands.RealReductive
  MeasureTheory MeasureTheory.Measure Set

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

namespace Langlands.Archimedean

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)
  [MeasurableSpace E] (μ : Measure E)

/-- Every mixed orbit word is uniformly bounded in the pointwise norm,
and every weighted `L¹` coordinate has uniformly bounded norm on the
specified parameter set. -/
def CoverSchwartzFamilyBoundedOn {Z : Type*} (f : Z → CoverSchwartzSpace R p μ) (Q : Set Z) :
    Prop :=
  ∀ (w : List (R.lieAlgebra ⊕ R.lieAlgebra)) (m : ℕ), ∃ M ≥ (0 : ℝ), ∀ z ∈ Q,
    (∀ y, ‖coverSchwartzOrbitDerivative R p μ (f z) w y‖ ≤ M) ∧
      ‖coverSchwartzDerivativeCLM R p μ w m (f z)‖ ≤ M

end Langlands.Archimedean

namespace Langlands.RealReductive.ParabolicPair

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)
  (hp : IsFiniteCentralCover p) (hP : IsMinimalParabolicPair P)

local notation "K" => R.coverMaximalCompact p

variable [CompactSpace (R.coverMaximalCompact p)]
  [LocallyCompactSpace (P.coverContractingParabolic p)]
  [LocallyCompactSpace E] [T2Space E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableMul E]
  [MeasurableSpace (P.CoverCompactQuotient p)] [MeasurableSpace P.oppositePair.nilradicalLieSpace]
  (μ : Measure E) [IsFiniteMeasureOnCompacts μ] [Measure.IsMulLeftInvariant μ]
  (κ : Measure (R.coverMaximalCompact p)) [IsHaarMeasure κ]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

local notation "Dir" => R.lieAlgebra ⊕ R.lieAlgebra
local notation "A" => coverAlgebraicScale R p
local notation "S" => CoverSchwartzSpace R p μ
local notation "O" => coverSchwartzOrbitDerivative R p μ
local notation "L" => coverSchwartzDerivativeCLM R p μ
local notation "Tr" => coverSchwartzLeftTranslate R p hp μ

local instance : SecondCountableTopology K :=
  TopologicalSpace.Subtype.secondCountableTopology (K : Set E)

/-- The pointwise and weighted `L¹` bounds for each normalized split
average grow at most geometrically in the integer split time. The
constants are uniform over the chosen compact set of parameters. -/
theorem exists_coverMinimalSchwartzSplitAverage_bounds {Q : Set P.ComplexDual}
    (hQ : IsCompact Q) (seed : C(K, V)) (N : ℕ) {β : ℝ} (hβ : 0 < β)
    (hScalar : ∀ ν ∈ Q, β ≤ ‖P.coverOppositeKernelScalar p hp hP κ ν seed N‖)
    (f : P.ComplexDual → S) (hf : CoverSchwartzFamilyBoundedOn R p μ f Q)
    (w : List Dir) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∃ D ≥ (1 : ℝ), ∀ ν ∈ Q, ∀ (n : ℕ) (u : C(K, V)),
      let g := P.coverMinimalSchwartzSplitAverage p hp hP μ κ ν seed N (n : ℝ) (f ν) u
      (∀ z, ‖O g w z‖ ≤ C * D ^ n * ‖u‖) ∧ ‖L w m g‖ ≤ C * D ^ n * ‖u‖ := by
  let b := Module.finBasis ℝ R.lieAlgebra
  let t := coverOrbitBasisWords R b w.length
  let e := 2 * w.length + m
  choose M hM hTest using fun v => hf v m
  let B := ∑ v ∈ t, M v
  have hB : 0 ≤ B := Finset.sum_nonneg fun v _ => hM v
  obtain ⟨C₀, hC₀, hTr⟩ := exists_coverSchwartzLeftTranslate_basis_bounds R b p hp μ w
  obtain ⟨B₀, hB₀, hScale⟩ := P.exists_coverSplitAverageTranslate_scale_nat_le p hp
  obtain ⟨D₀, hD₀, hNorm⟩ :=
    P.exists_norm_coverSplitAverageNormalization_nat_le p hp hP κ hQ seed N hβ hScalar
  let a₁ := A (P.coverA p ((1 : ℝ) • P.regularElement))
  have ha₁ : 1 ≤ a₁ := one_le_coverAlgebraicScale R p _
  let D := a₁ ^ e
  have hD : 1 ≤ D := one_le_pow₀ ha₁
  let U := C₀ * B₀ ^ e * B
  have hU : 0 ≤ U :=
    mul_nonneg (mul_nonneg hC₀ (pow_nonneg (zero_le_one.trans hB₀) _)) hB
  let H := β⁻¹ * ‖((P.coverOppositePowerMass p hp hP κ N : ℝ) : ℂ)‖⁻¹
  have hH : 0 ≤ H := by dsimp [H]; positivity
  let C := H * (κ.real univ * (‖seed 1‖ * U))
  refine ⟨C, mul_nonneg hH (by positivity), D₀ * D, one_le_mul_of_one_le_of_one_le hD₀ hD,
    fun ν hν n u => ?_⟩
  let j := P.coverSplitAverageTranslate p (n : ℝ)
  let weight := (innerSL ℂ (seed 1)).compLeftContinuous ℂ K u
  let c := P.coverSplitAverageNormalization p hp hP κ ν seed N (n : ℝ)
  let g := coverSchwartzLeftAverage R p hp μ κ j weight (f ν)
  have hWeight : ‖weight‖ ≤ ‖seed 1‖ * ‖u‖ := by
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun k => ?_
    change ‖inner ℂ (seed 1) (u k)‖ ≤ ‖seed 1‖ * ‖u‖
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm _ _) (norm_nonneg _))
  have hProduct (k : K) {r : ℕ} (hr : r ≤ e) {x : ℝ} (hx : x ≤ B) :
      C₀ * A (j k) ^ r * x ≤ U * D ^ n := by
    have hak : 1 ≤ A (j k) := one_le_coverAlgebraicScale R p _
    have hpow : A (j k) ^ r ≤ B₀ ^ e * D ^ n :=
      calc
        _ ≤ A (j k) ^ e := pow_le_pow_right₀ hak hr
        _ ≤ (B₀ * a₁ ^ n) ^ e := pow_le_pow_left₀ (zero_le_one.trans hak) (hScale n k) _
        _ = _ := by dsimp [D]; rw [mul_pow, ← pow_mul, Nat.mul_comm n e, pow_mul]
    calc
      _ ≤ C₀ * (B₀ ^ e * D ^ n) * B :=
        (mul_le_mul_of_nonneg_left hx
          (mul_nonneg hC₀ (pow_nonneg (zero_le_one.trans hak) _))).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC₀) hB)
      _ = _ := by dsimp [U]; ring
  have hpnt (z : E × E) (k : K) : ‖O (Tr (j k) (f ν)) w z‖ ≤ U * D ^ n :=
    ((hTr (j k) (f ν)).1 z).trans (hProduct k (Nat.le_add_right _ _)
      (Finset.sum_le_sum fun v _ => (hTest v ν hν).1 _))
  have hL (k : K) : ‖L w m (Tr (j k) (f ν))‖ ≤ U * D ^ n :=
    ((hTr (j k) (f ν)).2 m).trans (hProduct k le_rfl
      (Finset.sum_le_sum fun v _ => (hTest v ν hν).2))
  let M' := κ.real univ * (‖weight‖ * (U * D ^ n))
  have hM' : 0 ≤ M' := by dsimp [M']; positivity
  have hfinal : ‖c‖ * M' ≤ C * (D₀ * D) ^ n * ‖u‖ := by
    have h₁ : ‖c‖ ≤ H * D₀ ^ n := hNorm ν hν n
    have h₂ : M' ≤ κ.real univ * ((‖seed 1‖ * ‖u‖) * (U * D ^ n)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hWeight (by positivity))
        ENNReal.toReal_nonneg
    calc
      _ ≤ (H * D₀ ^ n) * (κ.real univ * ((‖seed 1‖ * ‖u‖) * (U * D ^ n))) :=
        mul_le_mul h₁ h₂ hM' (mul_nonneg hH (pow_nonneg (zero_le_one.trans hD₀) _))
      _ = _ := by dsimp [C]; rw [mul_pow]; ring
  dsimp only
  rw [P.coverMinimalSchwartzSplitAverage_eq_smul_leftAverage p hp hP μ κ]
  change (∀ z, ‖O (c • g) w z‖ ≤ _) ∧ ‖L w m (c • g)‖ ≤ _
  constructor
  · intro z
    let l := coverSchwartzOrbitDerivativeLinear R p μ w z
    change ‖l (c • g)‖ ≤ _
    rw [map_smul, norm_smul]
    exact (mul_le_mul_of_nonneg_left
      (norm_coverSchwartzOrbitDerivative_leftAverage_le R p hp μ κ j weight (f ν) w z (hpnt z))
      (norm_nonneg _)).trans hfinal
  · rw [map_smul, norm_smul]
    exact (mul_le_mul_of_nonneg_left
      (norm_coverSchwartzDerivative_leftAverage_le R p hp μ κ j weight (f ν) w m hL)
      (norm_nonneg _)).trans hfinal

end Langlands.RealReductive.ParabolicPair
