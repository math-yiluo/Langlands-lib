# The class of a Harish-Chandra module from a composition series

For an admissible finite-length module `X` and a composition series from zero
to the whole space, `GKCompositionClassStatement R` asserts that each successive
quotient is an admissible irreducible module of finite length. It expresses
`grothendieckGroup.ofObject R X` as the sum of the classes of these actual
quotients, including repetitions. The sum for a series of length zero is zero.

This is an internal consequence of the exact-sequence presentation in
`StandardModules.GrothendieckGroup`. The class of a successive quotient is the
difference of two consecutive submodule classes. This description allows one to
select factors by their central character when using the integral expansion in
Clozel–Delorme, *Le théorème de Paley-Wiener invariant pour les groupes de Lie
réductifs. II* (1990), §5.2, printed p. 212. That page discusses generation in
the compact-centre setting. The identity here uses only the algebraic
presentation and carries no compact-centre assumption.
