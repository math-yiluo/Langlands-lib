# From level counting to convergence of the selected mixed spectrum

`MixedSpectrum.Statement` gives the counting and Fourier steps of the
absolute convergence argument for one factored test in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, X.7.3,
pp. 1231–1233, equations (1)–(8). It gives a criterion for applying
`LeviPeak.Absolute` to an almost compact test. In particular the expression
of each compact trace in terms of the factored rows is an explicit input.

## Counting the terms

`Counted z r` requires a nonnegative spectral size \(r_i\), finiteness
of each sublevel set, and convergence of
\(\sum_i |z_i|(1+r_i)^{-k}\) for some natural number \(k\).
The extra finiteness controls the number of rows in a label even when
the trace weights can vanish.

The first assertion assumes `MultiplicityCounting.Statement` and uses
a unitary adelic representation with a `CountedDiscreteSpectrum`.
At a compact open finite level, choose pairwise inequivalent pointed
irreducibles \(P_j\) with unit vectors in blocks of eigenvalues \(e_j\).
Each \(P_j\) gives finitely many rows. Assume the sum of their absolute
weights is at most a uniform constant times its multiplicity, in the
finite subsum formulation. Require
\[
  1+|e_{\operatorname{source}(i)}|\le D(1+r_i)^a,\qquad D\ge 1.
\]
Then the rows satisfy `Counted`. The second assertion allows a finite
disjoint union of such families. The families can have different
counting exponents and come from different inducing groups.

## The compact tests and their selected spectrum

Assume the three finite-place estimates `PadicTraceBound.Statement`,
`EpsilonBound.Statement`, `FiniteTraceBound.Statement`, together with
`MixedTrace.Statement`, `MixedInversion.Statement` and
`CutSpectrum.Statement`. The finite components satisfy the hypotheses
of the finite trace bound and their phases are linear characters of
the common frequency variable. The ordinary and epsilon factors at
the infinite places are Schwartz and satisfy the uniform estimates
`MixedTrace.Rapid` with local parameters \(m_v(i)\). Set
\[
 r_i=\sum_{v\mid\infty}|m_v(i)|,\qquad
 g_i(p)=z_i\,\mathrm{MixedTrace.row}_i(p).
\]
Use `Counted z r` and assume \(r_i\) is bounded on each fibre of the
label map \(\ell\) to pairs of infinitesimal and outside Hecke characters.
For the smooth cutoffs of `LeviPeak.Cut`, the required expansion of the
normalized compact trace at label \(j\), height cutoff \(b_X\) and
frequency \(p\) is
\[
 \sum_{\ell(i)=j}\int g_i(u)\,\widehat b_X(p-u)\,du .
\]

Each \(g_i\) and its inverse transform are integrable. For every natural
number \(n\), the integral norms of \((1+\|p\|)^n g_i(p)\) are summable
over the rows. Each label has finitely many rows, its height coefficient
is integrable, and its frequency function equals the sum of those rows.
The selected functions satisfy `LeviPeak.Absolute`. Summing over the
labels recovers the row sums at each height, at each frequency, and
after integration over frequency.
