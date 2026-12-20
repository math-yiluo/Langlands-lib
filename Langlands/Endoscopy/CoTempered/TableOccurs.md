# Occurrence from a positive Jacquet count on a packet table

Source context: H. Atobe, W. T. Gan, A. Ichino, T. Kaletha, A. Mínguez and S. W. Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, Definition C.2.1. A nonzero derivative means that some constituent
`ρ|det|^x ⊠ τ` occurs in the semisimplified Jacquet module.

## Content

The module `Langlands.Endoscopy.CoTempered.TableJacquet` counts Jordan–Hölder multiplicities
along the parabolics `TableLevi` of a packet table. This module turns a positive count into an
occurrence in the sense of `ClassicalLevi.Occurs`. That is the notion used by
`IsAlmostSupercuspidal` and `ClassicalParabolics.OccursTwist`: an irreducible external tensor
that is a quotient of a subrepresentation of the normalized Jacquet module.

- `TableLevi.toClassicalLevi L hn`: the same parabolic, Levi and unipotent radical as a
  `ClassicalLevi E L.P`, with general linear rank `n > 0` and classical factor the group of
  points of `H'`.
- `TableLevi.occurs_of_multiplicity`: if `ρ ⊠ τ` has Jordan–Hölder multiplicity `m > 0` in the
  Jacquet module of `π` along `L`, then `(L.toClassicalLevi hn).Occurs π ρ τ`.
  - Irreducibility of the pulled-back tensor comes from a factor of the composition series that
    is equivalent to it (`LengthTwo.isIrreducible_of_equiv`).
  - The subquotient comes from `WeylBranchPieces.isSubquotient_of_positive_multiplicity`.
- `TableJacquetData.exists_occurs_of_coeff_pos`: for Jacquet operators satisfying
  `TableJacquetData.Actual`, a positive coefficient of `u' = (H', τ')` in
  `jac ρ d (single u 1)`, with `u = (H, π)`, comes from a parabolic `L = levi H (rank ρ) H'`.
  Along `L`, `seg ρ d ⊠ τ'` occurs in the Jacquet module of the model of `π`. The case without
  a parabolic is excluded, because there `Actual` forces the coefficient to be zero.

## Scope

Only the direction from counts to occurrence is proved here. The converse needs finite length
of the Jacquet modules, and it is not treated in this module.
