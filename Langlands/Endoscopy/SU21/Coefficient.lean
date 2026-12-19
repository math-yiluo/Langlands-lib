import Langlands.Endoscopy.SU21.CoefficientStrip
import Langlands.Endoscopy.SU21.IntertwiningContinuation

/-! # The meromorphic local coefficient for the nonsplit special unitary group -/

noncomputable section

open Langlands.HarmonicAnalysis
open scoped Topology

namespace Langlands.Endoscopy.SU21

universe u v

/-- The coefficient equation for every entire section, with continuation of
its intertwining image required and the equation tested for every representative. -/
def IsLocalCoefficient {F : Type u} {E : Type v} [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E] [CharZero E]
    [TopologicalSpace F] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [IsModuleTopology F E] [MeasurableSpace E]
    (ψE : UnitaryAdditiveCharacter E) (dx : AdditiveHaarMeasure E)
    (dy : AdditiveHaarMeasure (TraceZero F E)) (χ : Quasicharacter E)
    (μ : ContinuousMonoidHom (normOne F E) ℂˣ) (C : ℂ → ℂ) : Prop :=
  MeromorphicOn C Set.univ ∧
  (∀ z, ∀ v ∈ induced z χ μ, ∃ f, IsEntireSection χ μ f ∧ f z = v) ∧
  ∀ f, IsEntireSection χ μ f →
    (∃ d j, IsContinuedImage dx dy χ μ f d j) ∧
    ∀ d j, IsContinuedImage dx dy χ μ f d j →
      ∀ u : E, ψE.complex u ≠ 1 →
        let Ω := regularWhittaker ψE dx dy u
        let B := fun s => Ω (j s) / d s
        MeromorphicOn B Set.univ ∧
        ∀ z : ℂ, GenericIntertwining.LocalCoefficientGerm C (fun s => Ω (f s)) B z

/-- AGIKMS Proposition 2.7.4, with uniqueness as a meromorphic coefficient. -/
def CoefficientStatement {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
    (TF : F.TopologicalData) (TE : E.TopologicalData)
    [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
    [Algebra.IsQuadraticExtension F.Carrier E.Carrier] : Prop :=
  letI := TF.topology
  letI := TE.topology
  letI := TF.valuativeRel
  letI := TE.valuativeRel
  letI := TF.localField
  letI := TE.localField
  letI : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
  letI : CharZero E.Carrier := Algebra.charZero_of_charZero (Padic p) E.Carrier
  letI : FiniteDimensional F.Carrier E.Carrier := Module.Finite.right (Padic p) F.Carrier E.Carrier
  letI := LocalFieldTopology.totallyDisconnectedSpace F.Carrier
  letI := LocalFieldTopology.totallyDisconnectedSpace E.Carrier
  letI := borel F.Carrier
  letI := borel E.Carrier
  letI : BorelSpace F.Carrier := ⟨rfl⟩
  letI : BorelSpace E.Carrier := ⟨rfl⟩
  ∀ [IsModuleTopology F.Carrier E.Carrier] (ψ : UnitaryAdditiveCharacter F.Carrier)
    (dx : AdditiveHaarMeasure F.Carrier) (dy : AdditiveHaarMeasure (TraceZero F.Carrier E.Carrier))
    (dz : AdditiveHaarMeasure E.Carrier),
    IsSelfDual ψ dx → LineSelfDual ψ dy → IsSelfDual (TF.traceCharacter TE ψ) dz →
    ∀ (χ : Quasicharacter E.Carrier) (μ : ContinuousMonoidHom (normOne F.Carrier E.Carrier) ℂˣ)
      (η : Quasicharacter F.Carrier),
      (∀ a, ‖(χ a : ℂ)‖ = 1) → (∀ a, ‖(μ a : ℂ)‖ = 1) → IsNormSign E.Carrier η →
      let ψE := TF.traceCharacter TE ψ
      let C := coefficientFactor TF TE ψ dx dz η (restrictChar F.Carrier χ) (inducingChar χ μ)
      IsLocalCoefficient ψE dz dy χ μ C ∧
        ∀ D, IsLocalCoefficient ψE dz dy χ μ D → ∀ z : ℂ, D =ᶠ[𝓝[≠] z] C

end Langlands.Endoscopy.SU21
