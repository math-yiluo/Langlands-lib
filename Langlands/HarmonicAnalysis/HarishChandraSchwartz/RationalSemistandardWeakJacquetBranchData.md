# The Weyl inducing objects for the pointwise weak expansion

Waldspurger gives the Jacquet decomposition at a regular unitary parameter
in §V.1.1 and applies it in §VI.4.1(ii) of *La formule de Plancherel pour les
groupes p-adiques (d'après Harish-Chandra)*.

`weakJacquetBranch` takes the actual Weyl conjugate of an inducing
representative and reads it on the dynamic Levi of the inverse target
cocharacter. The split-centre subgroup and quotient Haar measure follow the
same conjugation and change of Levi presentation.
`weakJacquetBranch_equiv_literal` identifies its action with literal
inverse conjugation on the inducing carrier. A pullback by an ambient group
automorphism transports the elements of the normalizer and the corresponding
intertwiners. This gives normalizer regularity of each Weyl conjugate.

The source induction is admissible by compactness of the parabolic left
quotient. The regular unitary induction theorem at the trivial character
gives irreducibility of the source and branch inductions. The coefficient
identity of the actual normalized comparison then gives their equivalence.

Distinct Weyl lift classes give inequivalent branches by normalizer
regularity. The weak Jacquet length bound for discrete-series induction
applies to the canonical opposite presentation. Its Weyl quotient has the
same cardinality as the target quotient because opposite parabolics have
the same Levi.
