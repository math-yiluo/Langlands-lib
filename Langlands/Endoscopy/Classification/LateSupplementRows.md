# Leading rows and tensor series for the supplementary comparison

`LateSupplementRowsStatement` gives sufficient conditions for two inputs to
[the principal comparison](LatePrincipal.md). It also gives the resulting
product identity. These are conditional deductions for a fixed system of
compatible families.

## Local support and the spectral side

Arthur, *The Endoscopic Classification of Representations*, Corollary 3.5.3,
(3.5.12), pp. 163–164, and Mok, *Endoscopic Classification of Representations
of Quasi-Split Unitary Groups*, Proposition 4.3.9, (4.3.31), pp. 99–100, use a
comparison with nonnegative spectral coefficients. The finite support bound
for the local expansion can depend on the Hecke type. Terms with trivial last
entry among the local triples have vanishing coefficients. In `System.Relation`
the bound is on the evaluated local terms, and `forbidden` marks the indices
where the coefficients vanish identically.

`LeadingTests` uses the probes and `OrbitBlock` of
[HeckePositive](../../Stabilization/Global/HeckePositive.md). For every
nonnegative coefficient family and every spectral index it asks first for
a finite set of Hecke types. For **any** finite list of local labels there
must then be a finite block containing the index and probes with the following
properties.

* The tests in each probe have types in the chosen set. Each probe kills each
  allowed character on the list times any function of the away test.
* Against spectral characters the block has the specified leading terms,
  positive multiplicities, a nonzero diagonal contribution and the order
  and positivity conditions on its local entries. The weighted terms outside
  the block vanish after applying the probes.

The conclusion `System.Separates` asserts that every spectral coefficient in
such a relation is zero. The statement does not assert vanishing of all local
coefficients or construct the required probes. The system and probes must
encode the actual compatible tests, orbit conventions and support restrictions
in an application.

## Contribution of the composite datum

Arthur's supplementary argument uses the product contributions (5.4.13)
and (5.4.15), pp. 294–295, in the comparisons underlying Lemma 7.3.2.
`Expansion.TensorSeries` indexes the composite part of the given spectrum
by pairs. The coefficients are a common nonzero scalar $b$ times the two
multiplicities, and traces on tensor tests factor term by term. The two
weighted trace series must sum to $A(u)$ and $\Lambda(z)$ in the sense of
`HasSum`. The multiplicities are real and need no separate positivity
assumption for the product formula.

Then `Expansion.Contains` holds with the same $b$, coefficients and tests.
If the system has leading tests and the coefficients and local expansion
satisfy `Relation`, then $A(u)\Lambda(z)=0$ for all $u,z$. Deducing vanishing
of the second factor requires a nonzero value of the first. No such witness
or arithmetic realization of the comparison is assumed to follow from the
tensor decomposition.
