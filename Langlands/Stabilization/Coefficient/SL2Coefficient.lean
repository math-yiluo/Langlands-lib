import Langlands.Stabilization.Coefficient.SL2Centres

/-! # The global coefficient of a quadratic elliptic torus of `SL₂` -/

namespace Langlands.Stabilization.Coefficient

/-- The factor multiplying (5.9) of Labesse and Langlands, with all regular
rational elements of one torus for each quadratic extension. -/
def labesseLanglandsFactor : ℚ := (2 : ℚ)⁻¹ * (2 : ℚ)⁻¹

/-- The order of the component group of automorphisms modulo the dual group. -/
noncomputable def autComponentOrder {W : Type*} [Group W] [TopologicalSpace W]
    {L : Endoscopy.Data.TwistedMatrixLGroup W} {a : W → Endoscopy.Parameter.ComplexGL L.n}
    (D : Endoscopy.Data.EndoscopicDatum L a) : ℕ := componentOrder D.AutModDual

/-- All four expressions on the same ordinary datum with their common normalization. -/
def SL2CoefficientStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (E : IntermediateField F (AlgebraicClosure F))
    (h : Module.finrank F E = 2),
    let D := slTwoDatum E h
    (∃ A : GlobalData F D, SL2Coordinates E h A) ∧
      ∀ A : GlobalData F D, SL2Coordinates E h A →
        A.G.kernelOrder = 1 ∧ A.H.kernelOrder = 1 ∧ j A = 1 ∧
        barredCentreOrder D = 2 ∧ Nat.card D.Out = 2 ∧
        autComponentOrder D = 2 ∧ delta D = 1 / 2 ∧
        mwCoefficient A = 1 / 4 ∧ arthurCoefficient A = 1 / 4 ∧
        ksCoefficient A = 1 / 4 ∧ kottwitzCoefficient A = 1 / 4 ∧
        kottwitzCoefficient A = labesseLanglandsFactor

end Langlands.Stabilization.Coefficient
