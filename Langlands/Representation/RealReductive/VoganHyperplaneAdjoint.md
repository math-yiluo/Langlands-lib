# Coinduction represented by sequences

With the hypotheses of `VoganHyperplaneModule`, the zeroth coordinate `counit` represents the right adjoint to restriction along the hyperplane inclusion $i$. This is `Hyperplane.isRightAdjointValue`.

For a map $p$ from a restricted test module $T$ to the smaller module $W$, `transpose` sends $x$ to the sequence with entries $p(Y^n x)$. Commuting $Y$ through the group action gives the factor $\chi(k)^n$, hence the sequence has finite orbit span. The Lie equivariance follows by induction on $n$. At zero use the decomposition into the image of $i$ and the complementary line. The step is exactly $Y z=z Y+[Y,z]$ on $T$ and the defining recursion on sequences. The counit recovers $p$, and every intertwiner must have these coordinates since acting by $Y$ on sequences deletes the zeroth entry.

For a group intertwiner, `mapSeq` acts entrywise and preserves finite vectors. For a pair intertwiner the map equals the transpose of its composite with the counit, giving Lie equivariance. These formulas derive the adjunction and its action on maps internally from the complementary weight line.
