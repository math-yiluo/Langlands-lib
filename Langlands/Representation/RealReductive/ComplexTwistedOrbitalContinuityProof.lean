import Langlands.Representation.RealReductive.ComplexTwistedOrbitalContinuityStatement
import Langlands.Representation.RealReductive.TwistedOrbitProperProof
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Continuity of normalized twisted orbital integrals -/

noncomputable section

namespace Langlands.RealReductive

open Langlands.QuotientIntegration Langlands.Shimura Langlands.Shimura.ClozelRealPlace
  Langlands.TraceFormula MeasureTheory Set

attribute [local instance] ClozelRealPlace.complexGroup_borelSpace
  ClozelRealPlace.quotientMeasurableSpace ClozelRealPlace.quotient_borelSpace

set_option autoImplicit false

/-- The quotient average of a continuous compactly supported orbit pullback is
the descended function times the centralizer mass. -/
theorem complexTwistedOrbitalIntegral_mul_mass_of_isCompatible {n : ℕ}
    (σ : AlgebraInvolution ℝ (MatrixAlgebra n)) (μ : Measure (ComplexGroup n)) (t : ComplexGroup n)
    (μC : Measure (twistedCentralizer σ.inverseUnits t)) [μC.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (twistedCentralizer σ.inverseUnits t)))
    (hν : IsCompatible (twistedCentralizer σ.inverseUnits t) μ μC ν)
    (f : ComplexGroup n → ℂ) (hf : Continuous (fun x => f (twistedConj σ.inverseUnits x t)))
    (hc : HasCompactSupport (fun x => f (twistedConj σ.inverseUnits x t))) :
    ((μC univ).toReal : ℂ) * twistedOrbitalIntegral σ.inverseUnits t ν f =
      ∫ x, f (twistedConj σ.inverseUnits x t) ∂μ := by
  let H := twistedCentralizer σ.inverseUnits t
  let qf (x : ComplexGroup n) := f (twistedConj σ.inverseUnits x t)
  have hAverage : quotientAverage H μC qf =
      fun z => ((μC univ).toReal : ℂ) * twistedOrbitFunction σ.inverseUnits t f z := by
    funext z
    induction z using Quotient.inductionOn with
    | h x =>
      rw [quotientAverage_mk, show (fun k : H => qf (k.val * x)) = fun _ => qf x from
        funext fun k => congrArg f (twistedConj_left_mul σ.inverseUnits t k x), integral_const]
      simp only [measureReal_def, qf, Complex.real_smul]
      rfl
  have hFormula := hν.integral_formula qf hf hc
  rw [hAverage, integral_const_mul] at hFormula
  exact hFormula

theorem complexTwistedOrbitalContinuity (n : ℕ) :
    ComplexTwistedOrbitalContinuityStatement n := by
  intro σ J hJ hσ μ hμ f hf hfc C hC hK hReg
  let : μ.IsHaarMeasure := hμ
  let P := {p : ComplexGroup n × ComplexGroup n |
    p.2 ∈ C ∧ p.1⁻¹ * p.2 * σ.inverseUnits p.1 ∈ tsupport f}
  have hP : IsCompact P := (twistedOrbitProper n σ J hJ hσ C hC hK hReg).1 _ hfc
  have hQ : IsCompact (Prod.fst '' P) := hP.image continuous_fst
  have hFun : Continuous (fun p : ComplexGroup n × ComplexGroup n =>
      f (twistedConj σ.inverseUnits p.2 p.1)) :=
    hf.comp ((continuous_snd.inv.mul continuous_fst).mul
      ((continuous_inverseUnits σ).comp continuous_snd))
  have hSupport (t : ComplexGroup n) (ht : t ∈ C) :
      tsupport (fun x => f (twistedConj σ.inverseUnits x t)) ⊆ Prod.fst '' P := by
    refine closure_minimal ?_ hQ.isClosed
    intro x hx
    exact ⟨(x, t), ⟨ht, subset_tsupport f hx⟩, rfl⟩
  have hContinuous : ContinuousOn (fun t => ∫ x, f (twistedConj σ.inverseUnits x t) ∂μ) C := by
    apply continuousOn_integral_of_compact_support (μ := μ) hQ hFun.continuousOn
    intro t x ht hx
    by_contra hne
    exact hx (hSupport t ht (subset_tsupport (fun y => f (twistedConj σ.inverseUnits y t)) hne))
  refine ⟨hContinuous, ?_⟩
  intro t ht c O
  have hOrbit : Continuous (fun x : ComplexGroup n => x⁻¹ * t * σ.inverseUnits x) :=
    (continuous_id.inv.mul continuous_const).mul (continuous_inverseUnits σ)
  have hSlice : Continuous (fun x => f (twistedConj σ.inverseUnits x t)) := hf.comp hOrbit
  have hCompact : HasCompactSupport (fun x => f (twistedConj σ.inverseUnits x t)) :=
    IsCompact.of_isClosed_subset hQ (isClosed_tsupport (fun x => f (twistedConj σ.inverseUnits x t)))
      (hSupport t ht)
  let : O.centralizer.IsMulRightInvariant := O.rightInvariant
  exact complexTwistedOrbitalIntegral_mul_mass_of_isCompatible σ μ t O.centralizer O.quotient
    O.compatible f hSlice hCompact

end Langlands.RealReductive
