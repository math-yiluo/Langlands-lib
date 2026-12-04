# The positive-multiplier cosets of the real Harris domain

`harrisPositiveSubgroup` is the subgroup \(G^+\) of the real Harris group
\(G(\mathbb R)\) on which the multiplier \(\nu\) is positive, and
`isOpen_harrisPositiveSubgroup` shows that it is open. For \(n>0\) the
multiplier is positive on the Harris stabilizer \(K_\infty\)
(`harrisKInfinity_multiplier_pos`). Hence the projection
`harrisPositiveCoset` from \(G(\mathbb R)/K_\infty\) to
\(G(\mathbb R)/G^+\) is well defined. `harrisPositiveCoset_smul` shows
that it is equivariant for left translation by \(G(\mathbb R)\).

The module compares this with the unitary domain, the quotient of the
norm-one group by its compact subgroup, through the Library map
`harrisUnitaryDomainInclusion`.

- `harrisUnitaryDomainInclusion_injective`: the inclusion is injective,
  because the compact subgroup of the norm-one group is the preimage of
  \(K_\infty\) under the unitary inclusion.
- `harrisPositiveCoset_translate`: for \(t\in G(\mathbb R)\), the
  translate by \(t\) of the image of the unitary domain lies over the
  coset \(tG^+\), since norm-one elements have multiplier one.
- `exists_harrisUnitaryDomain_translate`: conversely, every point over
  \(tG^+\) is such a translate. For \(a\in G^+\), multiply \(a\) by the
  inverse of the scalar similitude `harrisSplitCentralScalar` with
  scalar \(\sqrt{\nu(a)}\). The product has multiplier one. The scalar
  belongs to \(K_\infty\), so the product represents the same point.
- `isOpenMap_harrisUnitaryDomainInclusion`: the inclusion is open. The
  normalization above is continuous on \(G^+\), since the multiplier and
  the positive square root are continuous. The preimage, under the
  projection \(G(\mathbb R)\to G(\mathbb R)/K_\infty\), of the image of an
  open set of the unitary domain consists of elements of \(G^+\). It is
  the preimage of that open set under normalization on the open subgroup
  \(G^+\), and is therefore open.

The positive-multiplier group and its stabilizer are those of
Harris–Taylor, *The Geometry and Cohomology of Some Simple Shimura
Varieties*, §III.1, printed p. 92
(`harris-taylor-2001-geometry-cohomology-simple-shimura`, SHA-256
`5be28164b61d6f6cc28dd9e6b990d669504f3470860b230ebbc97e3da10af56b`).

The injectivity and openness of the inclusion are proved in [The open unitary domain](../Unitary/HarrisUnitaryDomainOpen.md).
