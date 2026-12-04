# The cuspidal Weyl expansion indexed by Weyl classes matching both Levis

`EisensteinCuspidalTestIndexedIntertwiningExpansionStatement` is the
convergent tested constant-term formula of Bernstein–Lapid, §6.10,
(6.17)–(6.18). It has two additional conclusions. The Weyl classes
attached to the terms are pairwise distinct. A Weyl class `w` occurs on
a term whose source index is the whole original index `I` exactly when
`w⁻¹` carries the simple roots of the target Levi onto those of the
source Levi. `eisensteinCuspidalTestIndexedIntertwiningExpansion`
proves it by the argument of `eisensteinCuspidalTestSourcedIntertwiningExpansion`.
The terms are indexed by the minimal double-coset representatives
whose Bruhat piece has full target. Distinctness holds because the
lifts of distinct representatives have distinct Weyl classes. The
characterization of the full-source terms is the equivalence
`StandardBruhatConstantTermData.equalLeviIndexEquivMatchingRoots`.

`EisensteinCuspidalInducingWeylIndexedExpansionStatement` specializes
this to an inducing section cuspidal along its parabolic. Then the terms
with proper source vanish. The remaining terms are the intertwining
integrals of the original section at the original parameter. They are
indexed by an equivalence with `LeviMatchingWeylIndex`, which preserves
the Weyl class. The proof of
`eisensteinCuspidalInducingWeylIndexedExpansion` removes the proper
source terms and identifies each surviving source inclusion with the
identity, as in `eisensteinCuspidalInducingWeylExpansion`.

Both statements quantify over number fields in `Type`, the universe of
the full-endpoint criterion `StandardBruhatConstantTermData.fullEndpoints_iff`.

The exact indexing is the form of the Weyl sum used in the
dominant-contour pairing of Mœglin–Waldspurger, *Le spectre résiduel de
GL(n)*, §II.1, pp. 645–647 (`moeglin-waldspurger-1989-residual-spectrum`).
