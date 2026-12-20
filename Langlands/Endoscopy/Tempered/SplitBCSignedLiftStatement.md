# Signed lifts in the split symplectic and odd orthogonal groups

`SplitBCSignedLiftStatement` concerns the connected groups
\(\mathrm{Sp}_{2n}(F)\) and \(\mathrm{SO}_{2n+1}(F)\) over a p-adic field.
Take any cuts \(c\) of rank \(n\), and use `LeviBlocks.leviEquiv` for the
Levi subgroup of `SplitBC.standardParabolic`. In these coordinates its
elements are pairs \((a,h)\) consisting of a family of GL matrices and a
point of the same classical family of rank \(n-c.\mathrm{last}\).

For a family of widths \(d_k\), `SignedBlocks` consists of a permutation
\(\sigma\) preserving the widths and bits \(e_k\in\mathbb Z/2\).
The convention of `signedAction` is used throughout. Output \(k\) reads
input \(\sigma(k)\). `read` transports matrices along the equality of
widths, keeping their row and column order. `act` applies the identity if
\(e_k=0\), and otherwise the pinned inverse transpose
\(\theta_k=\mathtt{glTwist}(1,d_k)\), with trivial coefficient involution.
`parity` is \(\sum_k e_k d_k\bmod 2\) for a finite family.

The assertion is that each such signed permutation for the widths of
\(c\) admits a `GenericIntertwining.Lift` from the parabolic to itself
whose conjugation `w.levi` is

\[
 (a,h)\longmapsto ((\theta_k^{e_k}(a_{\sigma(k)}))_k,h).
\]

This is the forward action. The representation `w.act` uses its inverse.
No parity restriction is imposed. Exchanging a block with its dual in the
orthogonal model has determinant \((-1)^{d_k}\). The odd-dimensional
middle space allows a scalar sign correction that acts trivially by
conjugation, even when the smaller group has rank zero.

The assertion isolates the matrix realization behind the Levi action of
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
§1.7 pp. 23–24, §1.10 p. 30, Lemma 6.3.1 pp. 106–107 and §D.2 p. 181.
It is derived from the paired block form of the Levi embedding. A change
of basis by the signed antidiagonal on an exchanged pair gives the pinned
GL action. This assertion treats equal widths independently of the
parameters on the blocks. It neither classifies all normalizer cosets nor
identifies a specific Langlands–Shelstad representative or its normalized
operator.
