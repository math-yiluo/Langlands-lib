# Shelstad's elliptic stable orbital limit for the Harris group

`harrisShelstadEllipticLimit` proves `HarrisShelstadEllipticLimitStatement`, the
Harris-group form of Lemma 2.9.3 of Diana Shelstad, *Orbital integrals, endoscopic
groups and L-indistinguishability for real groups* (1983), p. 2.20 of the
manuscript. The statement's paired Markdown explains the normalization of the
compact-form masses modulo the positive real scalars and the Kottwitz sign.

The proof applies `unitaryStableOrbitalLimit` to the product indexed by the real
embeddings of \(E\), with rank `n` and signature `harrisSignature n C.distinguished`.
The map `harrisShelstadEllipticLimit_of_unitaryLimit` uses the diagonal Cartan
reduction and lifts the normalized diagonal sequence to convergent torus angles.
The Harris norm-one chart transports the test function and its non-elliptic
vanishing to this product. The reduction applies the unitary limit along the
regular angles and uses the regular and singular measure comparisons to obtain
the compact-form weights and Kottwitz sign of the original Harris statement.
