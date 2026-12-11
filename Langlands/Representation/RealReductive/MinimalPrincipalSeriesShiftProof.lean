import Langlands.Representation.RealReductive.InductionShiftOperator
import Langlands.Representation.RealReductive.NilradicalCoefficientSpace
import Langlands.Representation.RealReductive.MinimalParabolicRhoPositive
import Langlands.Representation.RealReductive.MinimalPrincipalSeriesShiftStatement

/-! # Proof of the shift of a minimal principal series into the region `Re(ν − ρ) > 0` -/

set_option autoImplicit false

noncomputable section

open Module Filter

namespace Langlands.RealReductive

universe u v w

namespace ParabolicPair

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

/-- The complexification of a real linear form takes real values. -/
theorem ComplexDual.ofReal_apply (α : Module.Dual ℝ P.splitPart) (H : P.splitPart) :
    ComplexDual.ofReal (P := P) α H = (α H : ℂ) :=
  rfl

/-- The space of left translates of `φ^{2j}` is a translation space. -/
theorem isTranslationSpace_nilradicalCoeffSpace (j : ℕ) :
    IsTranslationSpace (P.nilradicalCoeffSpace j) :=
  ⟨fun g _ hf => P.funLeftTranslate_mem_nilradicalCoeffSpace_of_mem g hf,
    fun hf => P.continuous_of_mem_nilradicalCoeffSpace hf⟩

/-- The members of the space of left translates of `φ^{2j}` are right covariant for the
exponent `4jρ`. -/
theorem isRightCovariant_of_mem_nilradicalCoeffSpace {j : ℕ} {f : G → ℂ}
    (hf : f ∈ P.nilradicalCoeffSpace j) :
    P.IsRightCovariant (ComplexDual.ofReal (P := P) (((4 * j : ℕ) : ℝ) • P.rho)) f := by
  intro x s
  rw [P.mem_nilradicalCoeffSpace_mul hf, P.nilradicalDet_pow_two_mul]
  congr 2
  rw [ComplexDual.ofReal_apply, LinearMap.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- **Choice of the shift**: for `j` large, `ν + 4jρ − ρ` lies in the open cone
`Re⟨·, α^∨⟩ > 0`, since `ρ` is positive on the trace duals of the finitely many positive
roots. -/
theorem exists_add_ofReal_rho_sub_mem_positiveConeTranslate (hP : P.IsMinimal)
    (ν : P.ComplexDual) :
    ∃ j : ℕ, ν + ComplexDual.ofReal (P := P) (((4 * j : ℕ) : ℝ) • P.rho) -
      ComplexDual.ofReal (P := P) P.rho ∈ P.positiveConeTranslate 0 := by
  have hev : ∀ α ∈ P.positiveRoots, ∀ᶠ j : ℕ in atTop, ∀ H : P.splitPart, P.IsTraceDual α H →
      0 < (ν H).re + ((4 * j : ℕ) : ℝ) * P.rho H - P.rho H := by
    intro α hα
    by_cases hex : ∃ H₀, P.IsTraceDual α H₀
    · obtain ⟨H₀, hH₀⟩ := hex
      have hρ := P.rho_pos_of_isTraceDual hP hα hH₀
      obtain ⟨N, hN⟩ := exists_nat_gt ((P.rho H₀ - (ν H₀).re) / P.rho H₀)
      refine Filter.eventually_atTop.2 ⟨N, fun j hj H hH => ?_⟩
      obtain rfl := hH.unique hH₀
      rw [div_lt_iff₀ hρ] at hN
      have h1 : (N : ℝ) ≤ ((4 * j : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ 4 * j)
      have h2 := mul_le_mul_of_nonneg_right h1 hρ.le
      linarith
    · exact Eventually.of_forall fun j H hH => absurd ⟨H, hH⟩ hex
  obtain ⟨j, hj⟩ := ((Filter.eventually_all_finite P.positiveRoots_finite).2 hev).exists
  refine ⟨j, fun α hα H hH => ?_⟩
  have h := hj α hα H hH
  change 0 < (ν H + ComplexDual.ofReal (P := P) (((4 * j : ℕ) : ℝ) • P.rho) H -
    ComplexDual.ofReal (P := P) P.rho H).re
  rw [ComplexDual.ofReal_apply, ComplexDual.ofReal_apply, LinearMap.smul_apply, smul_eq_mul,
    Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re]
  linarith

end ParabolicPair

/-- **The shift of a minimal principal series**: the statement
`MinimalPrincipalSeriesShiftStatement` holds. The shifted exponent is `ν + 4jρ` for `j` large, the
finite-dimensional representation is the left translation action on the span of the translates
of `φ^{2j}`, and the map is `F ⊗ f ↦ f|_K · F`. -/
theorem minimalPrincipalSeriesShift : MinimalPrincipalSeriesShiftStatement.{u, v, w} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R _ P hP d
  obtain ⟨j, hj⟩ := P.exists_add_ofReal_rho_sub_mem_positiveConeTranslate hP d.exponent
  let μ : P.ComplexDual := ParabolicPair.ComplexDual.ofReal (P := P) (((4 * j : ℕ) : ℝ) • P.rho)
  let E := P.nilradicalCoeffSpace j
  have hE : IsTranslationSpace E := P.isTranslationSpace_nilradicalCoeffSpace j
  have hcov : ∀ f ∈ E, P.IsRightCovariant μ f :=
    fun _ hf => P.isRightCovariant_of_mem_nilradicalCoeffSpace hf
  have hf₀mem : P.nilradicalCoeffDet ^ (2 * j) ∈ E := by
    simpa only [funLeftTranslate_one] using P.funLeftTranslate_mem_nilradicalCoeffSpace j 1
  have hf₀ : (P.nilradicalCoeffDet ^ (2 * j) : G → ℂ) 1 ≠ 0 := by
    simpa only [funLeftTranslate_one] using
      P.funLeftTranslate_nilradicalCoeffDet_pow_self_ne_zero j 1
  let c : ℂ := ((P.nilradicalCoeffDet ^ (2 * j) : G → ℂ) 1)⁻¹
  let w : E := c • ⟨P.nilradicalCoeffDet ^ (2 * j), hf₀mem⟩
  have hw1 : (w : G → ℂ) 1 = 1 := by
    change c * (P.nilradicalCoeffDet ^ (2 * j) : G → ℂ) 1 = 1
    exact inv_mul_cancel₀ hf₀
  have hwM : ∀ m : R.maximalCompact, (m : G) ∈ P.zeroLeviSubgroup → hE.op m w = w := by
    intro m hm
    have hmI : (m : G) ∈ P.inducingSubgroup := P.leviSubgroup_le_inducingSubgroup hm.1
    apply Subtype.ext
    change funLeftTranslate (m : G) (c • P.nilradicalCoeffDet ^ (2 * j)) =
      c • P.nilradicalCoeffDet ^ (2 * j)
    rw [map_smul, P.funLeftTranslate_nilradicalCoeffDet_pow j ⟨m, hmI⟩ m.2 hm]
  exact ⟨d.shift μ, hj, finrank ℂ E, hE.compactRep R, hE.lieRep R,
    MinimalPrincipalSeriesData.shiftMap d μ hE hcov,
    MinimalPrincipalSeriesData.shiftMap_surjective d w hwM hw1,
    fun Y Y' => ⟨MinimalPrincipalSeriesData.shiftMap_compactAction d μ hE hcov Y Y',
      MinimalPrincipalSeriesData.shiftMap_lieAction d μ hE hcov Y Y'⟩⟩

end Langlands.RealReductive
