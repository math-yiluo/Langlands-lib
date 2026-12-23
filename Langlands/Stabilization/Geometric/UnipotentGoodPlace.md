# Removing one good finite place

`CoefficientCase.GoodPlaceData A q` describes the data for comparing the
identity parts at $V$ by first adjoining a finite place $q\notin V$. This
is a derived use of the Levi rearrangement of Arthur, *A stable trace
formula I*, §10, pp. 139–140, together with the finite-place extraction
in *A stable trace formula III*, §9, pp. 128–131. Only the single-place
transfer at $q$ enters the rearrangement. There is no application of
Proposition 10.3 at the original set.

The family `contains` covers every unipotent part of the given case. It
is closed under the proper auxiliary groups appearing in `closed`. Every
member has original set $V$ and enlarged set $V\cup\{q\}$. Its
`StableLevel.PlaceInputs` require restriction laws, finiteness on the
chosen part, elliptic and product laws, the test data for the ordinary
expansion, quasi-split stability inputs and Hecke trace data for the
full group and all the indicated Levis at the enlarged set. The transport
of individual summands is a hypothesis conditional on the stable support
of the sources for that member and its proper auxiliaries.

`GoodPlaceData.stableSource` first applies the finite-place Hecke
comparison at the enlarged set to **each** source, then uses coefficient
recursion. In `GoodPlaceData.unipotentComparison`, `TestData.rows` obtains
the ordinary coefficient rows from the raw return and test return
statements. The stable support just proved permits `Transport.reindexing`
to use the Weyl rearrangement and single-place transfer statements. This
constructs a `ReturnRange`. Its rank induction supplies the proper
auxiliary identities at the original set. Evaluation of the remaining
contribution on the prescribed tests and the stable span in the
quasi-split case give the unipotent comparison at $V$.

The proof takes the recursion, coefficient range, translated vanishing,
Hecke extraction, invariant generation and the four return and
rearrangement statements as explicit premises. Existence of the local
and global data in `GoodPlaceData` is a separate hypothesis.
