# Proof of the principal class identity

`principalSystem` separates the always active singleton from the active
proper indices. The lifting and level conditions on the two summands are
exactly the given ones. Inactivity can occur only on the proper side. The
orbital map of the principal class is stable evaluation, so adjoining the
original test preserves matching, and restricting a match recovers the
proper matches.

Split the sum of finitely supported coefficient families over the two
summands. The singleton contributes the grouping of the stable coefficients
of its test because its weight is one and its transfer on classes is the
identity. For the forward implication extend the proper tests by the level
test and move that coefficient to the left. In the reverse direction
restrict the tests to the proper indices and use stability to identify the
principal coefficient with that of the level test. Use additivity of
`Finsupp.mapDomain` under subtraction in both directions. Splitting the
scalar sum on extended tests gives the final component identity directly.
