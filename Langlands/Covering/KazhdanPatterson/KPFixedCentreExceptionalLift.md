# Lifting with transfer only at exceptional finite places

This module derives a form of `liftOffPlace_of_matchedPowers` for a source given by irreducible metic local witnesses. Its definitions record the local conditions needed to choose the finite set in that theorem.

At a finite place, `IsKPOrdinaryGood` requires the covering degree to be a unit and the given linear realization to have a nonzero vector fixed by the standard integral subgroup. `IsKPOrdinaryGood.cofinite` uses the finite adelic smoothness of any one nonzero vector and the product formula finiteness property for the degree. The same vector works at almost every finite place.

For distinct places $a,b$, `HasExceptionalTransfer` requires a local splitting with determinant power transfer wherever `IsKPOrdinaryGood` fails outside $\{a,b\}$. Its lemma `of_coprime` supplies this hypothesis when the degree is coprime to each integer from two through the rank.

`liftOffPlace_of_exceptionalTransfer` assumes positive $r$ for rank $r+1$, matched powers for the given linear index, compatible central characters, the completion identifications, irreducible metic local witnesses, the local component lift statement, a supercuspidal source at $a$, an essentially square-integrable source at $b$, and `HasExceptionalTransfer`. For a nonzero finite invariant quotient measure and any orthogonal family of irreducible subrepresentations spanning the discrete part, some member is genuine, has the prescribed central action, lifts the source off $b$, and has a nonzero elliptic star value at $b$.

Choose precisely the two auxiliary places and the failures of `IsKPOrdinaryGood`. At the auxiliary places arbitrary splittings suffice. Use the splittings supplied by transfer everywhere else in this set. Apply local existence with the prescribed central character in each chosen splitting. Equivalence of irreducible ordinary models at each auxiliary place transports the two source conditions to the chosen metic witnesses. These data meet all the hypotheses of `liftOffPlace_of_matchedPowers`. A nonzero star value at $b$ leaves the character identity at $b$ open.
