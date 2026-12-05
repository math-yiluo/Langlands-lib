# The stalk at \((0,\infty')\): proof

This module proves `LocalFourierZeroInfinityGlobalStalkStatement`,
stated in `LocalFourierGlobalMonodromyInputs`: the first part of Laumon
1987, Lemme (2.4.2.1)(i), printed p. 162, specialised to \(K = j_!F[1]\),
together with Définition (2.4.2.3), printed p. 163, as used in the proof
of (2.5.5), printed pp. 167–168.
[Laumon 1987](https://www.numdam.org/item/PMIHES_1987__65__131_0/)

## Statement proved

Let \(k\) be a finite field, \(\ell\) a prime different from its
characteristic and \(\psi\) a nontrivial additive character of \(k\) with
values in \(\overline{\mathbb Q}_\ell\) (`PadicAlgCl ℓ`). Let \(F\) be a
lisse sheaf on \(\mathbb G_m\) and \(V\) a lisse sheaf on the punctured
trait at the origin with \(F|_{\eta_0} \cong V\). Then there are a system
\(S\) on the global chart at \(\infty'\) satisfying `IsSystem`, a system
\(T\) on the local chart, and an isomorphism from degree \(-1\) of the
stalk at the image of the closed pair \((0,\infty')\) of the vanishing
cycles of the shifted global Fourier kernel of \(j_!F[1]\)
(`zeroExtendedShift k ℓ F`) to \(F^{(0,\infty')}(V)\)
(`localFourierZeroInfinity ℓ ψ V`), which carries the action of each
\(\sigma\) in the Galois group of the generic point of the trait at
\(\infty'\) through \(S\) to its action through \(T\).

## Declaration

- `localFourierZeroInfinityGlobalStalk :
  LocalFourierZeroInfinityGlobalStalkStatement.{u}`.

## Proof

The module `LocalFourierZeroInfinityGlobalStalkReduction` proves
`localFourierZeroInfinityGlobalStalkReduction`, the implication
`LocalFourierChartComparisonStatement →
LocalFourierZeroInfinityGlobalStalkStatement` (both in universe `u`): it
represents \(V\) by the restriction of \(j_!F[1]\) to the trait at the
origin and passes the resulting comparison of vanishing cycles to the
stalk cohomology. The module `LocalFourierChartComparisonProof` proves
`localFourierChartComparison_proof :
LocalFourierChartComparisonStatement.{u}`, the Library form of Lemme
(2.4.2.1) on the three pointed charts. The theorem here is the first
applied to the second.

The proof uses the axioms `propext`, `Classical.choice` and `Quot.sound`
only.
