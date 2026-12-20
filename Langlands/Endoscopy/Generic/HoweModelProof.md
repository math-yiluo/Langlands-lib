# A homogeneous character germ from finite-dimensional restrictions

`Langlands.Endoscopy.Generic.howeModel` proves `HoweModelStatement`.
It supplies a criterion for the expansion and homogeneity used in
AGIKMS, Appendix D.3, pp. 183–184. The chart, action, pairing, measures,
orbit representatives and distributions are fixed throughout. The two
coefficient arrays are constructed from the Fourier germ of each character.

## The invariant fiber

Write \(N=\chi^{-1}(\{\chi(0)\})\). This fiber is closed by continuity.
Finite-dimensionality over the local field gives the Hausdorff, locally
compact, second countable topology and compact open exhaustion of \(Y\).
Coordinates in a finite product of copies of the field give total
disconnectedness. Thus `QuotientOrbital.descend` applies to every regular
and lower term, giving invariance and support equal to the orbit closure.
For each term `orbitScaling` turns its quotient formula and `OrbitModulus`
into square homogeneity at the specified dimension.

The lemma `cone_of_support` converts the two indexed families into the
finite set of points required by `CharacterGerm.FiniteCone`. On the
disjoint union of the index sets, let \(p\) select the representative
and \(M\) its distribution. The orbits through the finite image of \(p\)
cover exactly \(N\) by the given decomposition. For each point in the
image choose one preimage and take its distribution under \(M\), extending
by zero off the image. The support equality shows both that the selected
distribution is supported on the closure and that its support contains the
orbit. This choice works even when lower representatives repeat. Together
with continuity and invariance of \(\chi\) and the two homogeneity laws,
this proves `CharacterGerm.InvariantFiber`.

## Coefficients and orbital measures

Apply `Tempered.howeGermOfFiniteRange` with this invariant fiber and the
given Fourier germs. For each character the restrictions of the dilates
of its distribution \(Q\) by \(t_n^2\) to tests invariant under the
annihilator of \(U\) lie in one finite-dimensional space. That space
may vary with the character. The theorem supplies coefficients \(c,c'\)
and a neighborhood of zero for each character \(i\) on which all chart
test pairs \((\phi,f)\) with \(\phi\) supported there satisfy
\[
  \Theta_i(f)=\sum_a c(i,a)D_{\rm reg,a}(T\phi)
              +\sum_j c'(i,j)D_{\rm lower,j}(T\phi).
\]
This is `AtOne` for `D.withCoefficients c c'`, with the original Fourier
operator \(T\). Only the coefficient fields change, so the square
homogeneities and `InvariantFiber` still apply definitionally.

Use the expansion and homogeneities to build `GermModel`. The original
fiber decomposition, closed remainders, separation conditions and quotient
formulas furnish `OrbitFiber` directly. The same decomposition puts each
orbit inside \(N\), so `quotientOrbits` gives `Orbital` and `InvariantOrbital`
for every regular term. Here each regular orbit is locally closed because
its complement in the closed fiber is closed. The lower orbits require
no such assumption.
