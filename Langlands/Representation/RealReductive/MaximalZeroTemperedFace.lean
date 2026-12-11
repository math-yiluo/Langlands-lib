import Langlands.Analysis.MaximalZeroPolyhedralFace
import Langlands.Representation.RealReductive.ChamberPointParabolic
import Langlands.Representation.RealReductive.FaceRayDirection

/-! # A maximal zero face of a normalized coefficient expansion -/

set_option autoImplicit false

namespace Langlands.RealReductive.CoefficientExpansion

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P₀ : ParabolicPair R}

private theorem rootSum_nonneg {H : P₀.splitPart} (hH : H ∈ P₀.closedPositiveChamber)
    {η : Module.Dual ℝ P₀.splitPart} (hη : η ∈ AddSubmonoid.closure P₀.positiveRoots) :
    0 ≤ η H := by
  induction hη using AddSubmonoid.closure_induction with
  | mem α hα => exact hH α hα
  | zero => simp
  | add α β _ _ ha hb => exact add_nonneg ha hb

private theorem rootSum_nonneg_of_zero {H T : P₀.splitPart}
    (hH : H ∈ P₀.closedPositiveChamber)
    (hT : ∀ α ∈ P₀.positiveRoots, α H = 0 → 0 ≤ α T)
    {η : Module.Dual ℝ P₀.splitPart} (hη : η ∈ AddSubmonoid.closure P₀.positiveRoots) :
    η H = 0 → 0 ≤ η T := by
  induction hη using AddSubmonoid.closure_induction with
  | mem α hα => exact hT α hα
  | zero => simp
  | add α β hα hβ ha hb =>
    intro hz
    change α H + β H = 0 at hz
    have hα₀ := rootSum_nonneg hH hα
    have hβ₀ := rootSum_nonneg hH hβ
    exact add_nonneg (ha (by linarith)) (hb (by linarith))

/-- In a nonempty expansion with finitely many nonpositive leading exponents, there
is a standard face with a purely imaginary restricted exponent. Every active exponent
neutral at its regular element has strictly negative real part on directions that are
nonnegative on the roots vanishing there and strictly positive on at least one of them.
Every regrouping on this face has nonpositive exponents on the open split chamber. -/
def MaximalZeroTemperedFaceStatement : Prop :=
  ∀ (P₀ : ParabolicPair R) (hmin : P₀.IsMinimal)
    (E₀ : CoefficientExpansion P₀ (R.maximalCompact × R.maximalCompact)),
    E₀.HasFiniteLeadingExponents → E₀.exponents.Nonempty →
    (∀ μ ∈ E₀.leadingExponents, ∀ H ∈ P₀.closedPositiveChamber, (μ H).re ≤ 0) →
    ∃ H₀ : P₀.splitPart,
      let P := P₀.chamberPointParabolic hmin H₀
      ∃ h : P₀.StandardFace P,
        (∀ ν ∈ E₀.exponents, (ν H₀).re = 0 →
          ∀ T : P₀.splitPart, (∀ α ∈ P₀.positiveRoots, α H₀ = 0 → 0 ≤ α T) →
            (∃ α ∈ P₀.positiveRoots, α H₀ = 0 ∧ 0 < α T) → (ν T).re < 0) ∧
        ∀ E : CoefficientExpansion P
            (R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact), E.IsRegrouping h E₀ →
          (∀ ν ∈ E.exponents, ∀ H ∈ P.openPositiveChamber, (ν H).re ≤ 0) ∧
          ∃ ν ∈ E.exponents, ∀ H : P.splitPart, (ν H).re = 0

theorem exists_maximalZeroTemperedFace : MaximalZeroTemperedFaceStatement (R := R) := by
  classical
  intro P₀ hmin E₀ hfin hne hnonpos
  let roots := P₀.positiveRoots_finite.toFinset
  let I := hfin.1.toFinset
  let φ (μ : P₀.ComplexDual) : Module.Dual ℝ P₀.splitPart :=
    Complex.reCLM.toLinearMap.comp (show P₀.splitPart →ₗ[ℝ] ℂ from μ)
  have hI : I.Nonempty := by
    obtain ⟨ν, hν⟩ := hne
    obtain ⟨μ, hμ, _⟩ := hfin.2 ν hν
    exact ⟨μ, hfin.1.mem_toFinset.mpr hμ⟩
  have hφ (μ : P₀.ComplexDual) (hμ : μ ∈ I) (H : P₀.splitPart)
      (hH : ∀ α ∈ roots, 0 ≤ α H) : φ μ H ≤ 0 :=
    hnonpos μ (hfin.1.mem_toFinset.mp hμ) H
      (fun α hα => hH α (P₀.positiveRoots_finite.mem_toFinset.mpr hα))
  obtain ⟨μ, hμ, H₀, hH₀, hμ₀, _, hstrict⟩ :=
    Langlands.Analysis.exists_maximalZeroPolyhedralFace roots I φ hI hφ
  have hclosed : H₀ ∈ P₀.closedPositiveChamber :=
    fun α hα => hH₀ α (P₀.positiveRoots_finite.mem_toFinset.mpr hα)
  let P := P₀.chamberPointParabolic hmin H₀
  let h : P₀.StandardFace P :=
    ⟨P₀.chamberPointParabolic_splitPart_le hmin H₀, hclosed⟩
  have hincl (H : P.splitPart) (hH : H ∈ P.openPositiveChamber) :
      h.inclusion H ∈ P₀.closedPositiveChamber :=
    ParabolicPair.chamberPointParabolic_open_to_closed P₀ hmin H₀ hclosed H hH
  have hactive (ν : P₀.ComplexDual) (hν : ν ∈ E₀.exponents) (H : P₀.splitPart)
      (hH : H ∈ P₀.closedPositiveChamber) : (ν H).re ≤ 0 := by
    obtain ⟨ξ, hξ, η, hη, rfl⟩ := hfin.2 ν hν
    change ((ξ H) - Complex.ofReal (η H)).re ≤ 0
    rw [Complex.sub_re, Complex.ofReal_re]
    exact sub_nonpos.mpr ((hnonpos ξ hξ H hH).trans (rootSum_nonneg hH hη))
  refine ⟨H₀, h, ?_, ?_⟩
  · intro ν hν hz T hT hpos
    obtain ⟨ξ, hξ, η, hη, rfl⟩ := hfin.2 ν hν
    change ((ξ H₀) - Complex.ofReal (η H₀)).re = 0 at hz
    rw [Complex.sub_re, Complex.ofReal_re] at hz
    have hξle := hnonpos ξ hξ H₀ hclosed
    have hηge := rootSum_nonneg hclosed hη
    have hξ₀ : φ ξ H₀ = 0 := by
      change (ξ H₀).re = 0
      linarith
    have hη₀ : η H₀ = 0 := by linarith
    obtain ⟨α, hα, hα₀, hαT⟩ := hpos
    have hξT : (ξ T).re < 0 := hstrict ξ (hfin.1.mem_toFinset.mpr hξ) hξ₀ T
      (fun β hβ => hT β (P₀.positiveRoots_finite.mem_toFinset.mp hβ))
      ⟨α, P₀.positiveRoots_finite.mem_toFinset.mpr hα, hα₀, hαT⟩
    change ((ξ T) - Complex.ofReal (η T)).re < 0
    rw [Complex.sub_re, Complex.ofReal_re]
    exact (sub_le_self _ (rootSum_nonneg_of_zero hclosed hT hη hη₀)).trans_lt hξT
  · intro E hE
    refine ⟨?_, h.restrictExponent μ, ?_, ?_⟩
    · intro ν hν H hH
      rw [hE.1] at hν
      obtain ⟨ξ, hξ, rfl⟩ := hν
      exact hactive ξ hξ _ (hincl H hH)
    · rw [hE.1]
      exact Set.mem_image_of_mem _ (hfin.1.mem_toFinset.mp hμ).1
    · exact P.realPart_eq_zero_of_mem_openPositiveChamber
        (fun H hH => hnonpos μ (hfin.1.mem_toFinset.mp hμ) _ (hincl H hH))
        (H := P.regularElement) (fun _ hα => hα.2) hμ₀

end Langlands.RealReductive.CoefficientExpansion
