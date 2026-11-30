import Langlands.KTheory.ArchimedeanHilbertSymbol
import Langlands.KTheory.HilbertPowerQuotient
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Group.Units

/-!
# Laws of the archimedean Hilbert symbols

Moore, `moore-1968-group-extensions` (SHA-256
`dfd467339cc20e6eb9bd5d3fbdb06ea2fea8efebdeb479ccaaa4a12529a740d4`), §3: the Steinberg and
continuity laws (4)', (5)' of the norm residue symbol on p. 169, the real negative-pair
cocycle on p. 170, and the square classes of `ℝˣ` and `ℂˣ` in the proof of Theorem 3.2 on
p. 172. The unit groups carry Mathlib's topology on units, and `rootsOfUnity n F` carries
the subtype topology from `Fˣ`.
-/

namespace Langlands.KTheory

/-- The laws of the archimedean Hilbert pairings. For `n = 1` or `n = 2` the real pairing
`realHilbertSymbol n`, and for every positive `n` the complex pairing `complexHilbertSymbol n`,
has value `1` on every pair of units whose sum is `1` (Steinberg law), is jointly continuous
on pairs of units, and induces through `pairingOnUnitPowerQuotient` a pairing on units modulo
`n`-th powers whose two adjoint homomorphisms, `q` and `q.flip`, are injective
(nondegeneracy). -/
def ArchimedeanHilbertSymbolLawsStatement : Prop :=
  (∀ (n : ℕ) (hn : n = 1 ∨ n = 2),
    let s := realHilbertSymbol n hn
    let q := pairingOnUnitPowerQuotient n s
    (∀ a b : ℝˣ, (a : ℝ) + (b : ℝ) = 1 → s a b = 1) ∧
      Continuous (fun p : ℝˣ × ℝˣ ↦ s p.1 p.2) ∧
      Function.Injective q ∧ Function.Injective q.flip) ∧
  (∀ (n : ℕ) [NeZero n],
    let s := complexHilbertSymbol n
    let q := pairingOnUnitPowerQuotient n s
    (∀ a b : ℂˣ, (a : ℂ) + (b : ℂ) = 1 → s a b = 1) ∧
      Continuous (fun p : ℂˣ × ℂˣ ↦ s p.1 p.2) ∧
      Function.Injective q ∧ Function.Injective q.flip)

end Langlands.KTheory
