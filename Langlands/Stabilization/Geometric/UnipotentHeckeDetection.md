# Detecting an added index by matching finite Hecke tests

Arthur's product coordinates and finite transfer rows in *A stable trace formula I*, §§8 and 10, pp. 104–105, 108–109 and 139–140 and *A stable trace formula II*, §2, pp. 18–22, motivate testing the added coordinate by a whole space of functions. The unit alone can have value zero.

`Indexed.heckeOrbital` restricts each bounded orbital integral to the finite Hecke space. If these restrictions are linearly independent, `detects` shows that any nonzero added extended distribution has a nonzero evaluation already there. Indeed the finite transfer row represents the restriction as a finite linear combination of these integrals. Vanishing forces the row to be zero, hence forces vanishing on the entire added test space.

`RawFamilies.heckeIndependent` applies the measured orbital independence theorem with the finite Hecke space itself as test space. `heckeDetection` applies it also in the larger space, where ordinary product coverage and the presence of an original extended index imply nonvanishing of the extended distribution. These results use the raw source of a member of the resolved system, conjugacy measure comparison, inclusion of the finite Hecke tests and normalized measured classes.

For a continued proper datum, `Level.source_hecke` and `normalized_pair` assume both finite Hecke space inclusions and the full `TransferData.Hypotheses`. These hypotheses give existence and determination of matching at every finite place and jointly at infinity. They also require the fundamental lemma for unit tests at **every** finite place outside `A.data.exceptional`, including places outside the enlarged set \(W\). The exceptional set lies in \(V\) by `A.good`, so every added place is good.

`Level.source_hecke` applies `insertedPairs_source` and `insertedHecke_eq` to identify the source projection of the matching pair span with the finite Hecke space. Given a nonzero evaluation on that space, `normalized_pair` lifts the detecting function and scales the pair by the inverse evaluation. The result is a linear combination of matching pairs with source evaluation one.
