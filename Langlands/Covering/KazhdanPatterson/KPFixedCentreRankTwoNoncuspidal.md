# Detecting nonsupercuspidal ordinary lifts on elliptic powers

`HasKPFiniteNoncuspidalTraces` concerns a fixed splitting, twist and coefficient character. In each central sector and for one Haar measure, consider a family of pairs satisfying the character lift identity. Assume every ordinary member is nonsupercuspidal, the covered characters are pairwise distinct and each is nonzero on some test supported on the elliptic power locus. The condition says that the family is finite.

`HasKPFiniteNoncuspidalTraces.rankTwo` proves this for rank two over a nonarchimedean local field of characteristic zero, for every determinant twist in the Steinberg construction. The character lifts are hypotheses on the pairs. No assertion of the existence of lifts for arbitrary genuine representations is needed here.

For a nonempty family scalar-power compatibility identifies the ordinary scalar characters by evaluation of the prescribed central action on scalar lifts. In particular these scalar characters are trivial on the roots of unity of the covering degree. Apply the rank-two target dichotomy. In the nonexceptional case transport the lift to the full ordinary principal series. Detection on elliptic powers produces a nonzero covered character value on the star section. The elliptic character formula equates this value times a nonzero Weyl factor with a multiple of the ordinary principal series character at a regular elliptic element, which vanishes. Thus every ordinary member is exceptional.

Finally, equivalent ordinary targets would give equivalent genuine representations by fixed-centre uniqueness from star character determination, and therefore equal covered distributions. Pairwise distinctness and `finite_of_rankTwoExceptionalTargets` now give finiteness.
