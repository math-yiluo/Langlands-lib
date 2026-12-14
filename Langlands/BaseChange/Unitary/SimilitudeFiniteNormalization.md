# Finite orbital normalization

`Langlands.BaseChange.Unitary.SimilitudeFiniteNormalization` isolates the finite measure and stable sum assertions of `SimilitudePrescribedOrbitalFactorization`. Assume ordinary trace normalization and finite matching. For a rational ordinary parameter regular elliptic at the stabilizing place, there are ordinary and twisted local representatives at every finite place and a finite set $R_0$ containing the initial retained set $S$.

For every finite $R$ containing $R_0$, the same representatives work with a matching system of measures unchanged throughout $R$. The two stable sums agree away from the prescribed place, and both equal one outside $R$. This allows the set to be enlarged after the representatives have been chosen. The assertion leaves the global orbital product identities to a separate argument.

The statement follows from propagation of rational regularity, the local matching conditions, positivity of the ordinary stable sum almost everywhere and simultaneous scaling of ordinary and twisted centralizer measures.
