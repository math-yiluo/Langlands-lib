# Proof of the torus and inertia comparisons

`System.Parameters.levelComparison` proves `LevelComparisonStatement`.
The local comparison concerns (nr3) and (nr4) of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VII.1.6,
pp. 760–761. The proof works with pairs before choosing a positive
system, using the equivalence and Weyl action of VII.1.1 (3)–(4),
pp. 749–750.

## Independence of the representative

In `representative_iff`, a predicate invariant under `Related` descends by `Quot.lift`.
Applying the descended predicate to an equality of classes shows that
existence of a representative satisfying the test is equivalent to the
test on any specified representative.

For integrality the required invariance is exactly the Weyl invariance
of the integral orbit, supplied by `LevelChart.invariant` as in VII.1.5 (6),
p. 760. For inertia take related pairs with torus parameters \(m\)
and \(wm\). On inertia the ambient Galois action on the Weyl group is
trivial, so the second cocycle value has the form
\(a w\omega(\sigma)w^{-1}\) with \(a\in W(wm)\). Cancel \(a\) and
conjugate by \(w^{-1}\) to get the criterion in \(W(m)\). The converse
uses conjugation by \(w\).

Thus `Inertial` on a class means \(\omega(I_v)\subseteq W(m)\)
on any representative. If also \(\omega(I_v)\subseteq H\) and
\(H\cap W(m)=\{1\}\), each inertia value must be the identity. Conversely
the identity belongs to \(W(m)\). `inertial_iff_one` takes these hypotheses
on \(H\) explicitly. They express the property of the stabilizer of the
positive system used for the normalized cocycle in VII.1.7 (4), p. 765.

## Change of parameters

For VII.1.7 (3)–(4), pp. 764–765, `Compatible.tests` passes by quotient
induction to a representative and its image under
`Change.onPair`. Equality of the image of the integral orbit with the
target orbit gives the forward inclusion, and injectivity of the torus
map gives the reverse one. On inertia the shift is trivial and restriction
is the identity, so the new cocycle value is the image of the original
one under the Weyl homomorphism. `Change.central` carries it into the
required centralizer Weyl group. This proves the implication from the
endoscopic parameter to its image for the inertia test.

## Levels outside the prescribed places

For the implication used in VII.3.7, p. 794, `OutsideChanges` supplies
the intersection criterion of VII.1.6 (i)–(ii) under the root tests
(nr1)–(nr2), compatible local changes and commutation with localization.
The endoscopic `GoodLevel` hypothesis includes `Good`, so the criterion
gives both local tests at every finite place outside \(V\). Rewrite the
localization of the image using `localize` and transfer both tests there.
The separate `Good` hypothesis on the image allows the reverse direction
of the ambient criterion, giving `GoodLevel` for the image.
