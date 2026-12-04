import Langlands.HarmonicAnalysis.UnitConjugation.FourierBoundReduction
import Langlands.HarmonicAnalysis.UnitConjugation.RegularOrbitalFourierBoundProof

/-!
# Harish-Chandra's Theorem 4.4: local boundedness on the Lie algebra of `Aˣ`, proof

This module proves `Langlands.HarmonicAnalysis.LieAlgebraFourierBoundStatement`
(`lieAlgebraFourierBound`), clauses (1) and (3) of Harish-Chandra's Theorem 4.4 for the Lie
algebra `A` of the unit group of a finite-dimensional semisimple algebra over a nonarchimedean
local field of characteristic zero. The Fourier transform of a conjugation-invariant distribution
supported in the closure of the saturation of a compact set has a locally integrable density
`Θ`, and `|η|^{1/2} Θ` is bounded on compact sets. The proof applies the derivation
`lieAlgebraFourierBoundReduction` of Corollary 6.2 (via Remark 4.5) to
`regularOrbitalFourierBound`, which proves Theorem 6.1, the same bound for the orbital
distributions of regular elements.

Harish-Chandra, *Admissible invariant distributions on reductive p-adic groups* (notes by
DeBacker and Sally, 1999), Theorem 4.4, printed p. 31, Remark 4.5, printed p. 32, Theorem 6.1 and
Corollary 6.2, printed p. 38.
-/

universe u v

namespace Langlands.HarmonicAnalysis

/-- **Harish-Chandra's Theorem 4.4, clauses (1) and (3)**, for the unit group of a
finite-dimensional semisimple algebra `A` over a nonarchimedean local field of characteristic
zero: the Fourier transform of a conjugation-invariant distribution on `A` supported in the
closure of the saturation of a compact set is given by a locally integrable function `Θ`, and
`‖Θ‖ |η|^{1/2}` is bounded on every compact set (Corollary 6.2). -/
theorem lieAlgebraFourierBound : LieAlgebraFourierBoundStatement.{u, v} :=
  lieAlgebraFourierBoundReduction regularOrbitalFourierBound

end Langlands.HarmonicAnalysis
