import Langlands.Representation.Archimedean.UnitaryHilbertSquareIntegrability
import Langlands.Shimura.Unitary.HarrisBallCoefficientLp
import Langlands.Shimura.Unitary.HarrisBallCoefficientSquareIntegrability

/-! # From radial to Haar square integrability on the Harris chart -/

noncomputable section

open Filter MeasureTheory Langlands.Archimedean Langlands.FiniteVectors
open scoped ENNReal InnerProductSpace

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.Algebra.RankOneMatrix

attribute [local instance 100] LieRing.ofAssociativeRing

variable {r : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}
  {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [AddCommGroup V] [Module ℂ V]

local notation "G" => HarrisUnitaryGroup (r + 2) I d
local notation "K" => harrisUnitaryCompact (r + 2) I d
local notation "m" => (r + 1 : ℕ)
local notation "boost" => harrisBallBoost I d r
local notation "unitaryInclusion" => harrisUnitaryLieInclusion (r + 2) I
local notation "realForm" => harrisUnitaryLieRealForm (r + 2) I d

variable (U : HarrisUnitaryGroup (r + 2) I d →* (E →L[ℂ] E)) (j : V →ₗ[ℂ] E)
  (π : HarrisLieAlgebra (r + 2) I →ₗ⁅ℂ⁆ Module.End ℂ V)

local notation "πW" => π.comp (harrisWittLie d r)
local notation "ρ" => normCompactRepresentation K U
local notation "coeff" => harrisBallCoefficient U j

/-- The Lie action differentiates the unitary Hilbert action along real exponentials
on the image of the specified linear map. -/
def HarrisUnitaryDifferentiates : Prop :=
  ∀ (Y : HarrisUnitaryLieModel (r + 2) I d) (x : V),
    HasDerivAt (fun s : ℝ => U (harrisUnitaryExp (r + 2) I d (s • Y)) (j x))
      (j (π (unitaryInclusion ((realForm).incl Y)) x)) 0

/-- For an irreducible unitary action, the split spectral gap on a finite
coinvariant quotient of a compact-finite Lie submodule gives Haar square
integrability of all Hilbert coefficients. -/
theorem memLp_two_of_harrisUnitaryTempered [CompleteSpace E]
    [FiniteDimensional ℂ (V ⧸ positiveCoinvariantSpan (πW))]
    [MeasurableSpace (HarrisUnitaryGroup (r + 2) I d)]
    [BorelSpace (HarrisUnitaryGroup (r + 2) I d)]
    (μ : Measure G) [μ.IsHaarMeasure]
    (hcont : IsContinuousRepresentation U) (hirr : IsTopologicallyIrreducible U)
    (hU : ∀ g x y, inner ℂ (U g x) (U g y) = inner ℂ x y)
    (hd : HarrisUnitaryDifferentiates U j π)
    (hfinite : ∀ x, IsFiniteVector ρ (j x))
    (hstable : ∀ (k : K) (x : V), U k.val (j x) ∈ LinearMap.range j)
    (hne : ∃ x : V, j x ≠ 0)
    (htemp : ∀ p : ℝ, 2 < p → ∀ u v : E, IsFiniteVector ρ u → IsFiniteVector ρ v →
      MemLp (fun g : G => inner ℂ u (U g v)) (ENNReal.ofReal p) μ)
    (hgap : ∀ lam, (positiveCoinvariantSplit (πW)).HasEigenvalue lam → lam.re ≠ (m : ℝ)) :
    ∀ x y : E, MemLp (fun g : G => inner ℂ x (U g y)) 2 μ := by
  have hcurve (y : E) : Continuous (fun t => U (boost t) y) :=
    hcont.comp (continuous_harrisBallBoost.prodMk continuous_const)
  have hradial (x y : V) : IsHarrisBallRadiallyTempered m (fun t => coeff t x y) := by
    intro p hp
    have hp₀ : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    have h := (memLp_compactFiniteCoefficients_iff_harrisBallBoost μ U hcont hU
      hp₀ ENNReal.ofReal_ne_top).mp (htemp p hp) (j x) (j y) (hfinite x) (hfinite y)
    exact h.congr_norm ((hcurve (j y)).inner continuous_const).aestronglyMeasurable
      (Eventually.of_forall fun t => norm_inner_symm (j x) (U (boost t) (j y)))
  have hradial2 (x y : V) := memLp_two_of_harrisBallRadiallyTempered U j π hU hd hradial hgap x y
  obtain ⟨v, hv⟩ := hne
  let X := orbitSubrepresentation ρ (j v)
  let : FiniteDimensional ℂ X.toSubmodule := hfinite v
  have hX : X.toSubmodule ≤ LinearMap.range j := by
    change orbitSpan ρ (j v) ≤ LinearMap.range j
    exact Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hstable k v)
  have hXradial (x y : X.toSubmodule) :
      MemLp (fun t => inner ℂ x.val (U (boost t) y.val)) 2 (harrisBallRadialMeasure m) := by
    obtain ⟨x', hx'⟩ := hX x.property
    obtain ⟨y', hy'⟩ := hX y.property
    have h := hradial2 x' y'
    refine h.congr_norm (continuous_const.inner (hcurve y.val)).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    change ‖inner ℂ (U (boost t) (j y')) (j x')‖ = _
    rw [hx', hy']
    exact norm_inner_symm (U (boost t) y.val) x.val
  let vX : X.toSubmodule := ⟨j v, self_mem_orbitSpan ρ (j v)⟩
  have hvv := (memLp_compactSubrepresentationCoefficients_iff_harrisBallBoost μ U hcont hU
    (p := 2) (by norm_num) (by norm_num) X X).mpr hXradial vX vX
  let : μ.IsMulRightInvariant := harrisUnitaryHaarRightInvariant μ
  let : μ.IsInvInvariant := harrisUnitaryHaarInvInvariant μ
  exact memLp_two_coefficients_of_one U μ hcont hU hirr hv hv hvv

end Langlands.Shimura
