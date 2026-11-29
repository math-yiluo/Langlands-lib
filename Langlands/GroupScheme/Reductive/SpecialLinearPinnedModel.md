# Special linear coordinates for a split type A pinning

Let a simply connected group over a field have a split pinning whose
numbered simple roots have Cartan matrix \(A_n\).
`SplitPinning.exists_specialLinearPinnedModel` gives a group scheme
isomorphism from \(\mathrm{SL}_{n+1}\) and an isomorphism from its diagonal
torus to the pinned torus. The inclusion square commutes. The torus
isomorphism identifies the characters and cocharacters of the numbered
simple roots and coroots, and identifies each off-diagonal coordinate
root and coroot with a root and coroot of the given pinning.

The coordinate pinning has a full integral coroot span. Simple connectedness
gives the same property for the target pinning. The Cartan identification
therefore extends to a full root-datum equivalence by
`corootSpanCartanEquiv`. The pinned isomorphism theorem lifts it to a group
scheme isomorphism with the asserted lattice maps. The coordinate formula
`coroot_eq_corootChar` identifies the cocharacters that occur in those maps.

The type A subalgebras in Proposition 6.24 and Lemma 6.36 of Platonov and
Rapinchuk, *Algebraic Groups and Number Theory* (1994), §6.8, printed
pp. 391–392, motivate these coordinates. The general pinned statement
uses the same matrix root convention in arbitrary rank.
