import Langlands.Shimura.PEL.HarrisTaylorCMAverageDegreeStatement
import Langlands.Shimura.PEL.HarrisTaylorCMPeriodAverage

/-! # The period forms of a CM polarization and its integral average -/

noncomputable section
open CategoryTheory AlgebraicGeometry NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel Langlands.Global

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.InitialPolarization

/-- Retain the away comparison for the initial form together with the
integral Gram determinant and the scaling law for the averaged form. -/
def ComplexDegreeStatement : Prop :=
  ∀ {X : AbelianScheme ComplexBase} {P : Prerequisites.{0}} (J : InitialPolarization P X)
    {M : Type} [Field M] [NumberField M] [IsCMField M] (ρ : M →ₐ[ℚ] End0 X) (H : CMTraceBasis M)
    {q : ℚ} {N : ℕ} {g : X ⟶ J.W.dual P}, J.IsAverageModel ρ H q N g →
    ∀ (compatibility : RelativeFiniteWeilTransitionStatement.{0})
    {p : ℕ} [Fact p.Prime] {h : RationalProfiniteIntegerAdeleComparison}
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)
    (u : ComplexExponentialSystem) (f : u.RegularPeriodFrame ρ),
    ∃ Ω Ω' : ComplexRiemannForm (u.obj X).periodLattice,
      Nonempty (J.RegularAway ρ (u.normalizedRegularForm ρ f Ω) compatibility hAway complexTest) ∧
      u.normalizedRegularForm ρ f Ω' = q • averageForm (u.normalizedRegularForm ρ f Ω) H ∧
      ∀ {R : Type} [Fintype R] [DecidableEq R] (w : Module.Basis R ℤ (u.obj X).periodLattice),
        (Matrix.of (fun i j => Ω'.integralForm (w i) (w j))).det.natAbs = N

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.InitialPolarization
