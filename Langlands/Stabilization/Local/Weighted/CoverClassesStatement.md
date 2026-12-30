# Passage on supported orbital classes

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, III.3.1, p. 346, deduce two maps on orbital quotients from
the regular orbital integral lemma of pp. 344–345. `CoverClassesLaws`
is this deduction for the regular charts in `RegularPassage`.

`classes X V` is the image of the compact tests vanishing off \(V\) in
the simultaneous transfer quotient `X.tests.Q`. That quotient uses all
the regular forms normalized by the square root of the discriminant
and the chosen Haar measures on the group and neutral centralizers.
`acClasses X V` is the analogous image of the almost compact tests in
`(sourceChart X).almost.Q`, using the height slice at each orbit as
in II.1.6, pp. 197–198. All maps use the fixed coordinates on the
measure lines.

The hypotheses place the geometric comparisons of `CoverOrbitalLaws`
at every regular point inside the relevant open set. They include
regularity of the projected points, existence of the lifted conjugates,
agreement of discriminants and transport of quotient measures to the
indicated pieces. The full rational image \(H\) is normal and a finite
system of representatives of \(H\backslash G(F)\) exists.

There are unique linear maps
\[
 I(V,\omega)\longrightarrow I(V^\star),\qquad
 I(V^\star)\longrightarrow I_{\rm ac}(V,\omega)
\]
with the following effects on classes. The first sends the class of
\(f\) to the class of the test on \(V^\star\) given by
\(|U|^{-1}\sum_{u\in U}\omega(u)f(u^{-1}q(x)u)\), extended by zero.
The same linear map works for every set \(U\) of representatives.
The second sends the class of \(\varphi\) to the class of the extension
with value \(\varphi(x)\) at \(zq(x)\) for \(x\in V^\star\), vanishing
off \(V\). The test-level existence assertions are `CoverTestsLaws`.
