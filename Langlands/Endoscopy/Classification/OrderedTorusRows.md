# The two torus orbits in the ordered row

The lemmas in `PacketTable.Orbital` apply the normalized example of
`OrderedUnitMatch` to the ordered matching predicate of `PacketMatching`.
The source conventions are AGIKMS, arXiv:2410.13504v3, §1.6, p. 22,
ECR2 and Remark 1.6.1, and Kaletha, *Lectures on the Stable Trace Formula
with Emphasis on SL₂*, Example 3.37, pp. 74–75. The comparison below is
derived from the two Library presentations of the orbital equations.

## Comparing a row

`Ordered.equations_of_torus` uses the following geometric identifications
for every row of the given rational datum.

* The row corresponds to a torus point \(z\) with nonzero imaginary
  coordinate. The stable orbital integral of a pulled back product test
  is the point evaluation \(p(1)n(\beta(z))\).
* The chosen rational representatives are in bijection with the two
  classes indexed by `Bool`. For each representative \(q\), the product
  of the twist root, the extended transfer factor and the square root of
  the source discriminant at \(q\) is
  \(\kappa(t)\Delta(z,\delta_{e(q)})\) in the explicit formula. Here
  \(\Delta\) is `EllipticSL2.factor` with the given absolute value and
  scalar. The source discriminant is included exactly once.
* For each representative, the integral on the full stabilizer quotient
  of the chart source test agrees with `orbitValue` for that class on the
  test \(f\circ\alpha\). This is a condition on individual orbital
  distributions and their measures.

Apply `SimultaneousTransfer.matchingSum` in the full stabilizer convention.
This absorbs the neutral component index. Attach the membership proofs to
the rational representatives, reindex the two terms of `orbitSum` by the
bijection and apply the coefficient and integral identities separately.
The torus transfer equation at \(z\) now gives the chart equation. Only
the direction from the torus to the chart is used. No surjectivity of the
row map onto regular torus points is needed.

[PacketMatchingProof](PacketMatchingProof.md) applies this comparison to the
nonzero unit transfer at the installed embedding.
