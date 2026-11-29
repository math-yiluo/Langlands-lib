# Actual comparisons at semistandard orbit representatives

Waldspurger, [*La formule de Plancherel pour les groupes p-adiques*](https://doi.org/10.1017/S1474748003000082), V.3.1–2, p. 295, gives the normalized tensor comparison. IV.1, pp. 275–278, describes the fixed compact realizations. Here the comparison at a given orbit representative is read at the unit character of its own inducing object.

`exists_actualFamily` uses the same split-central quotient and Haar measure for each source representative. The target normalization pulls that measure back along inverse Levi conjugation. The actual translated comparison existence law gives the certified regular family for these data, and `comparisonAtOne` identifies its unit value with the two intrinsic coefficient fibers.

`actualFamily_certified` replaces any compatible target Haar witness by the canonical conjugate normalization. Proof irrelevance identifies the source normalizations. `actualFamily_bijective` transports the unit-parameter bijectivity of the certified comparison through the source and target fiber equivalences. `actualFamily_eq` applies presentation independence to the certified dynamic families and takes their values in the intrinsic fibers.
