# Descent of a translated face weight

`Facet.FaceAverageStatement` states a paired form of the lemma in §5.3 of
Waldspurger, *Endoscopie et changement de caractéristique, intégrales
orbitales pondérées*, pp. 1786–1791. The printed heading of the lemma
is “Lemme 5.1”. The averaging measure here is probability Haar on the
position compact. Thus both sides of the source formula are divided by
the volume of that compact.

## The varying test

Let \(M\subseteq L\subseteq G\) have roots \(S\subseteq T\subseteq R\),
and let \(Q\) be the parabolic with Levi \(L\) and roots \(q\).
The data in `Inherited.Parabolic.Slice` specify the restricted chart,
the grade of \(L\) at \((v,d)\), the special base at \(v_0\) with the
model prescribed by \(Q\), and the parabolics of \(L\) with Levi \(M\).
The matching real inner product is invariant. Haar measure on \(L(F)\)
gives its special compact mass one and the quotient measure uses the
largest compact of the stabilizer with mass one.

Write \(K_v\) for the full compact of \(G\) at \(v\). For \(x\in K_v\)
take the valuation height \(H_Q(x)\) in the common Levi flat, and the
permutation \(\rho(x)\) of the grade at \((v,d)\) in an enclosing chart.
`At.Inclusion.refl` permits this chart to be \(G\) itself. A larger
chart keeps the action on the original grade when the averaging group
shrinks, as in the passage to the test in §5.3(6).

The input \(\psi(H,\sigma)\) is an arbitrary test on the finite grade
of \(L\). Put \(f_x=\operatorname{rea}_L(\psi(H_Q(x),\rho(x)))\).
`Slice.integral` is

\[
 \frac{\Delta_L(z)^{1/2}}{\operatorname{vol}(K_v)}
 \int_{K_v}\int_{T_z(F)\backslash L(F)}
 f_x(\operatorname{Ad}(a^{-1})z)\,v_M^Q(ax)\,da\,dx .
\]

Here \(T_z\) denotes the stabilizer in \(L\), and group inclusions
and their differentials are implicit. `Slice.shifted` uses the actual
projected hull vertices of `FacetInheritedParabolic` with translation
\(x\). Only the weight has this translation in the inner integral.

## The expansion

`meanTest` takes the average of the tests pointwise by `FacetMean`.
The statement asserts that it gives one common test \(\varphi\) in
the two realizations. The displayed integral minus
\(J_M^L(z,\operatorname{rea}_L(\varphi))\) must equal

\[
 \sum_j c_j J_M^{L_j}(z,\operatorname{rea}_{L_j}(\varphi_j)),
 \qquad S\subseteq R(L_j)\subsetneq T.
\]

The paired inherited charts satisfy the rank and `WaldspurgerGood`
bounds. They have common transports, positions, words, Euclidean frame
and finite grade data as in `FacetHeightLaw`. The coefficients, lower
root sets, transports, positions, depths and tests are common. For each
field `Slice.Descends` chooses the realizations of the lower data before
varying the regular toral element of \(\mathfrak m(F)\) and the compatible
orbit measure. The indicated stabilizer inclusions and measures for the
summands are existential. Admissibility of \((v_0,0)\) and \((v,d)\)
for \(G\) entails admissibility of the correction pairs for their
respective transports.

## Auxiliary identities

`Slice.ofLeviBase` supplies the special position and fixer description
from `LeviBaseStatement` by identification of the two compact subgroups
with the same intersection. `Slice.inherited` retains the normalizing
words under restriction. When \(T\subsetneq R\), `Slice.lower` realizes
the top term as an ambient correction using the parabolic and its
given Levi. Its value agrees by definition with `Slice.value`.

For a constant family of tests, `integral_const` removes the membership
branch on \(K_v\) by congruence of restricted integrals. `meanTest_const`
applies `mean_const` pointwise. These identities apply in particular
to the full parabolic case used in §5.5. The module gives the statement
of the descent formula and these auxiliary proofs.
