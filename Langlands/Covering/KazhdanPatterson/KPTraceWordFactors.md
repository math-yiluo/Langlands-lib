# Local matching implies matching of the inserted tensor factors

`KPTraceCoverData.WordMatch` asks for the finite orbital identity at
one place after each local word acts on a pair of factors. The letters
are standard ordinary spherical tests and elements of a specified
covering corner. A Boolean flag selects the adjoint. The tests act by
integrals of translates through the completion map on the ordinary side
and the given coordinate map on the covering side. In the application
both input functions are full central averages. This local orbital
identity is an assumption.

`wordFactors` applies the assumption to a coordinate of the inserted
tensor. Triviality on the respective central level gives open kernel
and thus continuity of the two central characters. The centre is closed,
locally compact and second countable here, so its Haar measure is
sigma-finite. The ordinary change of completion is continuous by the
topology comparison for the finite local general linear group.
`kpTraceInsertWordAt.place` extracts the subword. Its translates preserve
continuity and compact support, and `kpTraceInsertWordAt.genuine`
preserves the inverse coefficient character. Commuting the full central
average with the subword gives exactly the ordinary and covering tests
in `WordMatch`.

`matchingFactors_of_wordMatch` starts with a pair with scaled tame
units outside a finite set, local test conditions on that set, the
factorization of full averages, and `LocalMatching`. The places allowed
in the word avoid that set, the elliptic place and a witness for
vanishing on exceptional powers. Enlarge the finite set by the places
actually appearing in the word. At those places `wordFactors` gives
the local test conditions and the orbital equalities. All other
coordinates are unchanged, including every infinite coordinate and the
two support or vanishing conditions. This proves `MatchingFactors` for
every ordered word, as used in the isolation of the ordinary class.
