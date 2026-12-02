import Langlands.GroupScheme.Examples.SU3RootNormalizedJumps
import Langlands.GroupScheme.Examples.SU3RootRescaledJumps

/-! # Adjusted Chevalley jump sets in quadratic root coordinates -/

noncomputable section

universe u v

open Langlands.GroupScheme.SU3Root

namespace Langlands.Geometry.Building

/-- The real values of a field valuation. The value of zero is infinite. -/
def realValueSet {L : Type v} [Field L] (ω : AddValuation L (WithTop ℝ)) : Set ℝ :=
  {r | ∃ x : L, ω x = (r : WithTop ℝ)}

/-- The lattice of integral multiples of a real step. -/
def valueLattice (step : ℝ) : Set ℝ :=
  Set.range fun n : ℤ => (n : ℝ) * step

variable {E : Type u} {L : Type v} [Field E] [Field L] [Algebra E L]
  [Algebra.IsQuadraticExtension E L] [Algebra.IsSeparable E L]

/-- The finite values of the extended valuation on the quadratic base field. -/
def quadraticBaseValueSet (ω : AddValuation L (WithTop ℝ)) : Set ℝ :=
  {r | ∃ x : E, ω (algebraMap E L x) = (r : WithTop ℝ)}

/-- `J_a`, the finite depths on the full multipliable root group after the trace-one shift. -/
def adjustedMultipliableJumpValues (ω : AddValuation L (WithTop ℝ)) : Set ℝ :=
  {r | ∃ p : rationalParameters E L, Parameters.depthA ω p =
    ((r + mu E L ω / 2 : ℝ) : WithTop ℝ)}

/-- `J_{a/2a}`, the jumps on the quotient by the double-root subgroup after adjustment. -/
def adjustedQuotientJumpValues (ω : AddValuation L (WithTop ℝ)) : Set ℝ :=
  {r | r + mu E L ω / 2 ∈ Parameters.quotientJumpValues (c := fieldInvolution E L) ω}

/-- `J_{2a}`, the jumps on the double-root subgroup after adjustment. -/
def adjustedDoubleJumpValues (ω : AddValuation L (WithTop ℝ)) : Set ℝ :=
  {r | r + mu E L ω ∈ Parameters.centralJumpValues (c := fieldInvolution E L) ω}

/-- The type R2 formulas of Kaletha–Prasad, Fact 6.5.1, in the coordinates of §3.2.
The base lattice has step `e * step`, so `e` is the index of the base value group. -/
def QuadraticChevalleyJumpsStatement : Prop :=
  ∀ (E : Type u) (L : Type v) [Field E] [Field L] [Algebra E L]
    [Algebra.IsQuadraticExtension E L] [Algebra.IsSeparable E L]
    (ω : AddValuation L (WithTop ℝ)) (step : ℝ) (e : ℕ),
    0 < step → (e = 1 ∨ e = 2) → (∀ z, ω (conjugation E L z) = ω z) →
    realValueSet ω = valueLattice step →
    quadraticBaseValueSet (E := E) ω = valueLattice ((e : ℝ) * step) →
      adjustedMultipliableJumpValues (E := E) ω = valueLattice (step / 2) ∧
      adjustedQuotientJumpValues (E := E) ω = valueLattice step ∧
      adjustedDoubleJumpValues (E := E) ω =
        if e = 1 then valueLattice step else Set.range (fun n : ℤ => (2 * n + 1) * step)

end Langlands.Geometry.Building
