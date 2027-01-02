# Closed orbits in rational twisted orbit closures

Let \(G\) be a connected reductive group over a nonarchimedean local field
\(F\) of characteristic zero, with automorphism \(\theta\) over \(F\).
`RationalOrbit.exists_closed` shows that the closure of each rational
orbit of \(p\) under \(g^{-1}p\theta(g)\) contains a point whose rational
orbit is closed. All orbit closures here use the local field topology.
No semisimplicity assumption is made on \(p\).

`RationalOrbit.ideal` is the ideal of regular functions vanishing at all
rational translates. The closure of the orbit is invariant by continuity
of conjugation. Continuity of each coordinate evaluation then gives
\(I(p)\subseteq I(q)\) whenever \(q\) belongs to this closure.

Suppose also \(I(q)\subseteq I(p)\). Apply the generic smoothness and
local openness result `exists_isOpen_inter_eq_image` of `RationalClassOpen`
to the orbit map at \(q\). It gives an open set whose intersection with
the zero set of the orbit map kernel is the image of a principal open on
rational points. Rational density supplies a translate of \(q\) there.
Some translate of \(p\) therefore lies in the open set. Every function in
the kernel vanishes on the orbit of \(q\), hence on that of \(p\). Thus
this translate of \(p\) lies in the stated image. Undoing conjugation
shows that \(q\) belongs to the original rational orbit.

Choose a point in the closure whose vanishing ideal is maximal among
those attained there. Such a point exists by noetherianity of the affine
coordinate ring. Its orbit is closed by the preceding argument.

This is an auxiliary deduction for the local transfer problem in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.4.11(i)–I.4.12, pp. 95–97. It allows a closed invariant set
of singular source points to be studied near its closed rational orbits.
