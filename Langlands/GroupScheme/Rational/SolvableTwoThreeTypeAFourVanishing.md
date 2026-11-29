# Type A₄ cocycles over the solvable {2, 3} compositum

`Langlands.GroupScheme.SolvableTwoThreeTypeAFourVanishingStatement` states
that every cocycle on a finite Galois cover of the solvable \(\{2,3\}\)
compositum of a totally complex number field is trivial when its group is
simply connected, absolutely almost simple and of type \(A_4\).

The proof applies `typeAFourCocycleVanishingCriterion` over the compositum.
A finite extension of degree at most four of this compositum has degree one,
so in particular the criterion's quadratic extension is impossible. The
compositum is algebraic over the original totally complex number field.
`reducedNormUnits_surjective_of_odd_prime_of_totallyComplex` therefore gives
surjectivity for each central simple algebra of reduced degree five.

These are the norm and inner-type inputs to the use of \(A_4\) groups in
V. Platonov and A. Rapinchuk, *Algebraic Groups and Number Theory* (1994),
§6.8, proof of Proposition 6.25, printed pp. 394–396.
