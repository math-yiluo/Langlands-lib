# The regular path between two orders of tempered blocks

These lemmas treat the upper arrow and the first part of the right
column of `MiddleRectangleStatement`. The diagram comes from AGIKMS,
Theorem 3.4.2, pp. 73–75, especially Step 1 and the regularity observation
in Step 2 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The argument applies to any irreducible admissible tempered blocks and
any permutation of them. The same character and self-dual measure are
used throughout.

Reading the original data \((D,\pi,s)\) in order \(r\) means acting by
\(r^{-1}\). Write \(\tau\) for the permutation of the original list and
\(r'\) for the order chosen on the permuted list. The permutation
\(w=(r')^{-1}\tau r\) then takes the first ordered list to the second.
Indeed, the target index \(i\) retrieves the original entry
\(r(r^{-1}(\tau^{-1}(r'i)))=\tau^{-1}(r'i)\). This identity identifies
the block sizes, the dependent family of representations and the
parameters. These are the three transports in `IsNormalizedTo`.

## Bijectivity

`acrossOrders_bijective` assumes that both ordered lists have weakly
decreasing real parts of the exponents. From any such list, every
inversion has nonnegative real gap, so `temperedHolomorphy` supplies
holomorphy of the normalized operator for any permutation. Apply this to
\(w\), then to \(w^{-1}\) from the second list, then to \(w\) from the
twice permuted list, whose exponents equal the first list's exponents
coordinate by coordinate. The normalized cocycle gives bijectivity via
`normalizedValue_bijective_of_inverse_holomorphic`. Existence and
uniqueness follow from `IsNormalizedHolomorphicAt.exists_value` and
`IsNormalizedValue.unique`. Substitution of the target equalities reduces
the target transport to the identity, so these conclusions also hold for
the named target in `IsAcrossOrders`.

## Composition

`IsReorderingValue.normalizedTo` exhibits the transport built into
`reorderingMap` by cancelling a permutation against its inverse.
`acrossOrders_comp_reordering` takes any upper value \(U\) and any
reordering value \(A'\) down to the permuted list. It needs the order
condition only on the first list. The direct permutation
\(r'w=\tau r\) starts there, so its normalized operator is regular too.
Substituting the intermediate equalities of shapes, blocks and parameters
allows `normalizedValue_comp` to identify its value with \(A'U\), retaining
the final transport from \(A'\). Thus the composite satisfies
`IsNormalizedTo` for \(\tau r\). This uses no value for \(\tau\) on the
original unsorted data.
