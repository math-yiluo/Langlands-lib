# Embedding a finite extension of a p-adic trait

Let $K$ be finite over $\mathbf Q_p$ with a specified embedding into
$\overline{\mathbf Q}_p$. Let $E$ be a `FiniteDvrExtension` of the spectral
integers of $K$, with ring $R$ and fraction field $M$. The theorem `extendTrait`
produces an embedding of $M$ into the same algebraic closure extending the given
one. Every element of $R$ then has valuation at most one in the multiplicative
convention. The ring $R$ has characteristic zero and its residue field is finite
of characteristic $p$.

The argument uses the identification `padicIntegers` of the norm integers of
$\mathbf Q_p$ with $\mathbf Z_p$, which in particular supplies the base DVR
property. Since $M/K$ is finite, the embedding extends by algebraic closedness.
The comparison `FiniteDvrExtension.spectralIntegersEquiv` identifies $R$ inside
$M$ with its spectral integers. The map `extensionIntegersMap` for the extended
embedding therefore gives the valuation bound. Characteristic zero follows by
mapping into $M$. The spectral integers of $M$ are finite over the base norm
integers, so finiteness of the residue field follows from that of $\mathbf F_p$.
The induced inclusion of $\mathbf F_p$ in the residue field gives its
characteristic.
