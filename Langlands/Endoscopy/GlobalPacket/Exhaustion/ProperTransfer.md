# Proper transfer at a fixed level

This is a derived step for the discrete comparison in Arthur, *The
Endoscopic Classification of Representations*, Theorem 1.5.2, pp. 45–46,
and Mok, *Endoscopic Classification of Representations of Quasi-Split
Unitary Groups*, Theorem 2.5.2, pp. 34–35. Its immediate origin is the
ordinary case of `StandardModel.LevelComparisonStatement`, applied with
the principal stable value unchanged. `ProperProducts` needs separate
expansions of the proper spectral sum and the whole stable sum, even when
the ambient copy type is empty.

`LocalPacket.LiftedAt` assumes an empty copy type and fixes component
forms, fibres, sign and weight data. A specified subgroup $H_0$ of a group
$O$ controls the common number of lifts through its index. In the
classical application this is the stabilizer of the lift in the outer
group. The abstract statement only uses the index. The full system has a
distinguished active datum of weight one, intended to be the principal
datum. No further property of that datum is used. The assumptions `Descends` and
`BalancedFactors` concern constancy on regular and elliptic fibres and
reciprocal local proportionality, respectively.

For every symmetric level test require both sets of data below.

* `LevelComparison.RegularAt` gives the lifts over the proper Levi and
  regular-class pairs, Weyl orders, determinants, sums of the actual
  proper traces in the joint fibre, and the matches for Weyl regrouping.
* On a matching family of tests, `LevelComparison.EllipticAt` gives the
  decomposition of the stable components by datum and parameter pairs,
  including the outer cosets, coefficients, and the translation of
  representatives by the distinguished element. The input values are the
  components of the given class rows evaluated on that family.

Both regroupings have determinant parameter one and the same component
signs. `ProperTransferStatement` deduces `LocalPacket.ProperAt`, using
$[O:H_0]/|\mathcal S_\psi|$ as the common constant. It does not derive
the lifting data, the absence of copies, or the local intertwining
identities. No ambient trace is specified by subtracting a proposed packet
contribution.
