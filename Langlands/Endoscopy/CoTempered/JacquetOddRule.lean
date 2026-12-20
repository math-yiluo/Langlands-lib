import Langlands.Endoscopy.CoTempered.JacquetSpectrum
import Langlands.Endoscopy.ECR.PreviousDerivative

/-! # Theorem C.4.4 (1) for a Jacquet spectrum

The derivative of order `m - 1` at a block `ρ ⊠ S_d` of odd multiplicity `m`, realized
through the decomposition `π = Δ([-x, x]_ρ)^l ⋊ π'` of the proof of AGIKMS Theorem C.4.4. -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Packet ECR

universe w v a i o r

namespace JacquetSpectrum
variable {W : Type w} [DecidableEq W] (X : JacquetSpectrum.{w,v,a} W)

/-- A realized derivative of order `m - 1` for the label `σ` at `(ρ, d)`, where
`m = (X.param σ).count (ρ, d)`. The decomposition `D` writes `σ` as the image of a
smaller label `D.r` under the `l`-th power of the induction `D.A` by the full segment,
with `m = n + 2l + 1`. The image of `D.r` under the `l`-th power of the induction `D.B` by
the doubly shortened segment is the single label `τ`, whose blocks are those of `σ` with
`m - 1` copies of `(ρ, d)` lowered to `(ρ, d - 2)`, and whose component character agrees
with that of `σ` on its blocks. -/
structure OddPrevious (σ : X.Rep) (ρ : W) (d : ℕ) where
  D : PreviousDerivative (X.jac ρ d) (X.code σ) ((X.param σ).count (ρ,d))
  τ : X.Rep
  lower : (D.B ^ D.l) (Finsupp.single D.r 1) = Finsupp.single (X.code τ) 1
  param : X.param τ = JacquetBlocks.residualB (X.param σ) ρ d ((X.param σ).count (ρ,d))
  gen : ∀ c e, (c,e) ∈ X.param τ → X.gen τ c e = X.gen σ c e

end JacquetSpectrum

/-- AGIKMS Theorem C.4.4 (1) for the derivative system of a Jacquet spectrum: if every
block of length at least two has a realized top derivative (`JacquetSpectrum.Top`), and
every vanishing top power at an odd multiplicity has a realized derivative of order
`m - 1` (`JacquetSpectrum.OddPrevious`), then the extraction `X.prev` at order `m - 1`
satisfies the odd-multiplicity rule `DerivativeSystem.OddRule`. -/
def JacquetOddRuleStatement : Prop :=
  ∀ {W : Type w} [DecidableEq W] (X : JacquetSpectrum.{w,v,a} W),
    (∀ σ ρ d, 2 ≤ d → (ρ,d) ∈ X.param σ → Nonempty (X.Top.{w,v,a,i,o,r} σ ρ d)) →
    (∀ σ ρ d, 2 ≤ d → Odd ((X.param σ).count (ρ,d)) →
      X.power ρ d σ ((X.param σ).count (ρ,d)) = 0 → Nonempty (X.OddPrevious σ ρ d)) →
    X.system.OddRule X.prev

end Langlands.Endoscopy.CoTempered
