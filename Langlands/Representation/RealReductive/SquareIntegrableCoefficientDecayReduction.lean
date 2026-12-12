import Langlands.Representation.RealReductive.HilbertNilradicalVanishing
import Langlands.Representation.RealReductive.SquareIntegrableChamberDecay
import Langlands.Representation.RealReductive.SquareIntegrableCoefficientDecayStatement
import Langlands.Representation.RealReductive.ZeroProjectionFiniteness

/-! # Reduction of order-zero coefficient decay to scalar asymptotics -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open MeasureTheory
open scoped InnerProductSpace ENNReal

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]

/-- The order-zero seminorms of a square-integrable compact-bifinite centre-finite
function are finite, given the scalar asymptotics theorem. -/
theorem nu_lt_top_of_squareIntegrable_function (hAsym : CoefficientAsymptoticsStatement.{u,v})
    (hR : R.IsInnerType) (d : R.IwasawaCoordinates) (μ : Measure R.zeroGroup) (hμ : μ.IsHaarMeasure)
    (f : G → ℂ) (hfZ : IsEnvelopingCenterFiniteFunction R f) (hfK : IsKBifiniteFunction R f)
    (h2 : MemLp (fun g : R.zeroGroup => f g) 2 μ) (r : ℝ) :
    HarishChandraSchwartz.nu (fun g : R.zeroGroup => RealReductiveGroup.sphericalXi d (g : G))
      (fun g : R.zeroGroup => R.cartanLength (g : G)) r (fun g : R.zeroGroup => f g) < ⊤ := by
  obtain ⟨P, hP, rfl⟩ := d.exists_minimalPair
  let F (g : G) := f (R.zeroProjection hR g)
  have he : (fun g : R.zeroGroup => F g) = (fun g : R.zeroGroup => f g) := by
    funext g
    simp [F]
  have hZ : IsEnvelopingCenterFiniteFunction R F := hfZ.zeroProjection hR
  obtain ⟨E, -, hfinite, hg, hi, -⟩ := hAsym 𝔸 G R hR P hP F hZ (hfK.zeroProjection hR)
  have hχ : ∀ (a : R.splitComponent) (g : G), F ((a : G) * g) =
      ((1 : R.splitComponent →* ℂˣ) a : ℂ) * F g := by
    intro a g
    simp [F]
  have hneg : E.HasStrictlyNegativeLeadingExponents := by
    have hl := hi ⟨1, continuous_const, by simp, hχ⟩ 2 (by norm_num) μ hμ
    have h2' : MemLp (fun g : R.zeroGroup => F g) (ENNReal.ofReal 2) μ := by
      rw [he]
      simpa using h2
    intro ν hν H hH hpos
    simpa using hl.mp h2' ν hν H hH hpos
  have hcont : Continuous F := by
    let := moduleNormedRing 𝔸
    let := moduleNormedAlgebra 𝔸
    let := R.expChartedSpace
    obtain ⟨V, d₀, x, hx, hs, -⟩ := hZ
    rw [← hx]
    exact (hs x).continuous
  have hb : ∃ B > 0, ∀ k : R.maximalCompact, ‖F k‖ ≤ B := by
    obtain ⟨B,hB⟩ := isCompact_univ.bddAbove_image
      (hcont.norm.comp (continuous_subtype_val (p := fun g => g ∈ R.maximalCompact))).continuousOn
    exact ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
      fun k => (hB ⟨k, Set.mem_univ _, rfl⟩).trans (le_max_right _ _)⟩
  rw [← he]
  exact CoefficientExpansion.nu_lt_top_of_strict_leadingExponents hR hP hb hfinite hg hneg r

/-- Scalar asymptotics imply the square-integrable coefficient estimates under unitarity on
`K` alone. -/
theorem squareIntegrableCoefficientDecay_of_asymptotics
    (hAsym : CoefficientAsymptoticsStatement.{u,v}) :
    SquareIntegrableCoefficientDecayStatement.{u,v,w} R := by
  intro hR d μ hμ π hK dπ hdπ x hx y hy hyZ h2 r _
  let ℓ : StrongDual ℂ π.Space := innerSL ℂ x
  exact nu_lt_top_of_squareIntegrable_function R hAsym hR d μ hμ (fun g => ⟪x, π.action g y⟫_ℂ)
    (isEnvelopingCenterFiniteFunction_coefficient π.toFrechet dπ hdπ ℓ ⟨y, hy⟩ hyZ)
    (NilradicalVanishing.isKBifiniteFunction_coefficient_of_compactUnitary (π := π)
      hK x y hx hy.1) h2 r

end Langlands.RealReductive
