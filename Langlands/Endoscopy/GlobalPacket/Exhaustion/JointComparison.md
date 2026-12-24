# Weighted comparison on a joint family of tests

Arthur, *The Endoscopic Classification of Representations*, §3.3, p. 145,
after Corollary 3.3.2, and Mok, *Endoscopic Classification of Representations
of Quasi-Split Unitary Groups*, arXiv:1206.0882v5, (4.3.4) and (4.3.13)–(4.3.17),
pp. 92–94, motivate the main and proper terms of `HeckeLevi.Comparison`.
The packet projection uses the character selection of Arthur §1.5,
Theorem 1.5.2 and Mok §2.5, Theorem 2.5.2. This module derives a continuity
argument relating these two parts of `OccurrenceModel.Matches`.

Fix the level $S$, the radius, the class and a linear family of tests $f_b$
with parameter in a complex seminormed space. Write $P(f_b)$ for the proper
Levi contribution at this level. For any matching transfer $y$, write $E(y)$
for the sum of the weighted endoscopic components. `Selected.SplitAt` asserts
that one selected trace $R$ satisfies

$$R(f_b)+P(f_b)=E(y)$$

on the entire level. `splitAt_of_comparison` obtains this from the Hecke
comparison and the identity of classes. `splitAt_of_ordinary` specializes
the ordinary branch of `HeckeSplitStatement` under its spectral and expansion
hypotheses. `exists_matching` uses the bound on the given test and level
transfer for each active datum. The inactive tests can be taken to be zero.

`OccurrenceModel.WeightedProducts` assumes that on each separated generator
one matching transfer gives the packet product plus the proper term. The
finite trace values stay fixed on $S$, and the products at infinity give
the entries of a continuous joint trace table. `WeightedProducts.extend`
cancels the proper contribution on the generators. By `Selected.RankBound.trace`
the resulting selected trace is continuous, so `OnProducts.extend` identifies
it with the joint projection on the closed span. Adding back the proper term
at the limit gives the identity for **every** matching transfer there. No
choice of a continuous family of transfers or continuity of each individual
proper term enters the proof.

`WeightedProducts.matching` obtains the last equality in `Matches` on a
factorable table at all infinite places together with $S$.
`WeightedProducts.generators` covers both a separated generator and a test
in the closed span with zero table. In the latter case every infinite local
value is set to zero. A number field has an infinite place, so these products
are zero. The result leaves the separated identities, admissibility, norm
and dimension bounds, and realization of the trace table as hypotheses.
