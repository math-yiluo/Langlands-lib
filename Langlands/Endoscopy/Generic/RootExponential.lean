import Langlands.Endoscopy.SimultaneousTransfer.Bifactor
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Root characters on small exponential neighborhoods -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open SimultaneousTransfer Filter NormedSpace
open scoped _root_.Topology Classical

universe u

/-- The leading term of a function with constant term `c` and derivative `d`
when either its constant term or its linear term is nonzero. -/
def rootLeading {K : Type u} [Field K] (c d x : K) : K := if c = 0 then d * x else c

/-- Leading argument for a restricted root with norm `z * exp x`. The
constant or linear term is taken before division by the a-datum. -/
def rootLinearArgument {K : Type u} [Field K] (b : Bool) (s : ℂˣ) (z a : Kˣ) (x : K) : K :=
  if s = 1 then 1
  else if b then
    if s = -1 then rootLeading (z.val + 1) z.val x
    else rootLeading (z.val ^ 2 - 1) (2 * z.val ^ 2) x / a.val
  else rootLeading (z.val - 1) z.val x / a.val

/-- A single punctured neighborhood works for all a-data, dual norms and
root types. A square factor invisible to the character can be removed
from the argument of the linear term. -/
def RootExponentialStatement : Prop :=
  ∀ {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K]
    [CompleteSpace K] (χ : Kˣ →* ℂˣ) (z : Kˣ), Continuous χ →
    ∀ᶠ x in 𝓝[≠] (0 : K), ∃ w : Kˣ, w.val = z.val * exp x ∧
      ∀ (b : Bool) (s : ℂˣ) (a : Kˣ), ∃ h : rootArgument b s w a ≠ 0,
        ∀ (t : Kˣ) (y : K), χ t ^ 2 = 1 → t.val ^ 2 * y = x →
          ∃ h' : rootLinearArgument b s z a y ≠ 0,
            χ (Units.mk0 _ h) = χ (Units.mk0 _ h')

end Langlands.Endoscopy.Generic
