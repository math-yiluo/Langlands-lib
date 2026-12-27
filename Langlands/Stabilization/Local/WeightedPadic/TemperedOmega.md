# Tempered twisted traces on the rational orbital quotient

Let \(M\) denote a `SourceSpace` over a characteristic zero nonarchimedean
local field \(F\) in `Type`. Write \(H=M(F)\) for its acting group and
\(\delta\) for the rational origin. The chosen automorphism induces
\(\theta\) on \(H\), so \(\delta g=\theta(g)\delta\). As in
Waldspurger, *La formule des traces locale tordue* (arXiv:1205.1100v2),
§2.1 pp. 30–31, there is a rational point and the twist has finite order
on the center. Here the latter follows from the finite geometric outer
order in `Source`. The continuous character \(\omega\) belongs to that
same source. `AdmissibleCharacter` requires it to be unitary and trivial
on the \(\theta\)-fixed part of the center of \(H\).

## Representations

`TemperedOmega M` packages the representations of §2.5 p. 36 in this chart.
Take a smooth complex representation \(\pi\) of \(H\), admissible and of
finite length over the group algebra. An invertible linear map \(A\)
specifies \(\widetilde\pi(x\delta)=\pi(x)A\). The condition
\[
  \pi(\theta(g)) A = \omega(g) A\pi(g)
\]
is exactly right covariance. Together with left covariance it gives the
two-sided transformation law of §2.5. A common positive Hermitian form is
invariant under \(\pi(H)\) and \(A\). Equivalently it is invariant under
every twisted operator, since \(A\) is one of them and
\(\pi(x)=\widetilde\pi(x\delta)A^{-1}\). We use the underlying finite
length condition as in §2.5 and allow reducible representations.

`TemperedConstituents` specifies ordinary temperedness by the matrix
coefficient convention of `Langlands.Representation.Classification.Tempered`.
For every irreducible smooth subquotient \(\tau\), presented by an injection
\(B\hookrightarrow\pi\) and a surjection \(B\twoheadrightarrow\tau\) of
representations, require `IsTemperedModCenter` for \(\tau\). It requires
admissibility and a unitary central character, with all absolute smooth
matrix coefficients in \(L^{2+\epsilon}(H/Z(H))\) for every \(\epsilon>0\).
The quotient carries its Borel structure and `Measure.haar`. The central
character may depend on the constituent. All the representation carriers
in this test are taken in the same arbitrary universe.

## Kernel and descent

`TemperedOmega.trace` is `BaseChange.twistedDistribution` for \(M.D.dg\),
the Haar measure in the orbital data. Thus the character on compact smooth
tests is the finite-rank trace of \(\pi(f)A\), integrating \(f(x)\pi(x)\)
with positive argument in the left chart. `TemperedTraceStatement` asserts
\[
 \bigl(\forall p\in\widetilde M_{\rm reg}(F),\ M.D.normalized(p)(f)=0\bigr)
 \quad\Longleftrightarrow\quad
 \bigl(\forall\widetilde\pi,\ \operatorname{tr}(\pi(f)A)=0\bigr).
\]
The index on the right runs over `TemperedOmega M`. This is the kernel
assertion from §6.1 p. 128. The direction from traces to orbital forms
already follows from the irreducible case of §5.5 pp. 126–127.

Here `Regular` is the strongly regular semisimple locus with commutative
centralizer and torus as neutral component, as in §4.1 p. 103. In §4.2
p. 103 the orbital integral has multiplier \(D^{1/2}\) and integrand
\(\omega(x)f(x^{-1}p x)\) on the quotient by the full rational centralizer
\(Z\), with value zero if \(\omega\) is nontrivial there. `Source.normalized`
uses the rational points \(Z^\circ(F)\) of the neutral component in the
denominator. `Source.components` gives counting measure on the intermediate
finite coset space. By `CentralizerIndexStatement` the latter integral is
the former times the positive rational component index, including the
vanishing by cancellation when \(\omega\) is nontrivial on \(Z\).
Consequently the kernel is unchanged. `SourceSpace` supplies convergence
of the regular integrals.

For any full lattice coordinates \(e\), `TemperedOmega.traceAt` uses
`Spectral.imaginaryTrace` in the reindexed chart with zero shift. Its
twist multiplies the integrand by the positive phase at the height, in
accord with §§2.6 and 6.4, pp. 38 and 132–133. The second assertion gives
a unique family of linear forms on `(latticeOrbits M e).compact.Q`
agreeing on representatives with these traces, continuous in the twist
for every class and separating classes already at twist zero. Indeed
multiplication by a height phase preserves the regular orbital kernel by
`OrbitalChart.atHeight`, and a compact test meets only finitely many
heights. This explains the passage from the kernel criterion to the
family. The statement does not include the Paley–Wiener image assertion.
