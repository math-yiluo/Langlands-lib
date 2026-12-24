import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitCells
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWeylConvergence

/-! # Absolute convergence in the full split half-plane -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.SplitRadical

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence Langlands.HarmonicAnalysis
  MeasureTheory RootFourier

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R} {F : Type*} [RCLike F]
  {ι : SL2.G F →ₜ* G} (p : SplitRadical ι P) {w : WeylLift P P} {ν : P.ComplexDual}

theorem quotient_height (hw : ι sl2Weyl = w.rep) (x : F) :
    w.height (p.quotient w x) = (Split.height x / 2) • p.H := by
  change P.iwasawaHeight ((ι (sl2Upper x))⁻¹ * w.rep) = _
  have he := p.chart x
  rw [SL2.chart, map_mul, map_inv, mul_inv_rev, inv_inv, hw] at he
  exact he

/-- The real exponent of the radial weight in squared row length. -/
def order (ν : P.ComplexDual) : ℝ := ((ν p.H).re + P.rho p.H) / 2

theorem quotient_weight (hw : ι sl2Weyl = w.rep) (ν : P.ComplexDual) (x : F) :
    w.weight ν (p.quotient w x) =
      ‖Split.deform (p.order ν : ℂ) (fun _ => 1) (SL2.chart x)‖ := by
  rw [WeylLift.weight, p.quotient_height hw, map_smul, map_smul, Complex.real_smul,
    smul_eq_mul, Split.deform, Split.rowHeight_chart, mul_one, Complex.norm_exp]
  simp only [order, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  congr 1
  ring

variable [MeasurableSpace F] [BorelSpace F] [MeasurableSpace G] [BorelSpace G]
  (μ : AdditiveHaarMeasure F) [MeasurableSpace w.domain] [BorelSpace w.domain]

theorem integrable_weight (hw : ι sl2Weyl = w.rep) (hν : 0 < (ν p.H).re) :
    Integrable (w.weight ν) (p.quotientMeasure μ w) := by
  have hc : Split.UpperNorm 0 (fun _ : SL2.G F => (1 : ℂ)) := by
    intro a y g
    simp
  have hd : (Module.finrank ℝ F : ℝ) < 0 + 2 * (p.order ν : ℂ).re := by
    rw [Complex.ofReal_re, order, p.rho μ]
    linarith
  have hi := (hc.deform (p.order ν : ℂ)).integrable μ.measure
    (Split.continuous_deform continuous_const _) hd
  apply (integrable_map_measure (w.continuous_weight ν).aestronglyMeasurable
    (p.continuous_quotient w).measurable.aemeasurable).mpr
  simpa only [Function.comp_def, p.quotient_weight hw] using hi.norm

variable {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}

/-- The unnormalized Weyl operator in the positive split half-plane. -/
def operator (hw : ι sl2Weyl = w.rep) (hν : 0 < (ν p.H).re) (hσ : σ.IsUnitary)
    (hl : w.MeasureLaw (p.quotientMeasure μ w)) : w.Operator σ ν :=
  w.integralOperator hσ (p.integrable_weight μ hw hν) hl

theorem realizes (hw : ι sl2Weyl = w.rep) (hν : 0 < (ν p.H).re) (hσ : σ.IsUnitary)
    (hl : w.MeasureLaw (p.quotientMeasure μ w)) :
    w.Realizes (p.quotientMeasure μ w) (p.operator μ hw hν hσ hl) :=
  w.realizes_integralOperator hσ (p.integrable_weight μ hw hν) hl

variable {p μ}

theorem operator_coefficient {ψ : UnitaryAdditiveCharacter F} {ℓ : σ.Space →L[ℂ] ℂ}
    {Ω : ∀ x, Whittaker.functionals P.nilradicalSubgroup (p.character ψ) (Ind P σ x)}
    {Ω' : ∀ x, Whittaker.functionals P.nilradicalSubgroup (p.character ψ) (Ind P (w.act σ) x)}
    (hw : ι sl2Weyl = w.rep) (hν : 0 < (ν p.H).re) (hσ : σ.IsUnitary)
    (hl : w.MeasureLaw (p.quotientMeasure μ w))
    (h : EntireJacquet (p.cell μ) (p.character ψ) σ ℓ.toLinearMap Ω)
    (h' : EntireJacquet (p.cell μ) (p.character ψ) (w.act σ) ℓ.toLinearMap Ω')
    {m : ℕ} {η : Fˣ → ℂˣ} {s v₀ γ : ℂ} (b : SplitCompact ι σ ℓ η)
    (hr : SplitRadial η m v₀) (hm : Module.finrank ℝ F = m)
    (hs : ν p.H = (m : ℂ) * (s + v₀)) (hc : SplitFormula ψ μ m η s γ)
    (f : P.normalizedInductionSmooth σ ν) :
    γ * (Ω' (w.parameter ν)).val (p.operator μ hw hν hσ hl f) = (Ω ν).val f :=
  p.coefficient hw (p.realizes μ hw hν hσ hl) h h' b hr hm hs hc f

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.SplitRadical
