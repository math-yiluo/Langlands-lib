# Finite representatives along a norm chart

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.1.8 pp. 11–12 and I.2.4 pp. 34–35, describes the geometric
correspondence and indexes the matching sum by rational classes
(`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
The following consequences for the finite systems in [MatchingRows](MatchingRows.md)
use characteristic zero, affine source and projected target, and a locally
finite type source.

* `NormData.SameConjugators.reindex` takes two rows with regular matches
  $p,q$ admitting [common conjugators](NormFamily.md). It carries a given
  finite system in the first row bijectively to a system in the second.
  Each corresponding pair arises from $p,q$ by a single geometric conjugator.
  Indeed, apply the [bijection of matching loci](NormConjugate.md) to
  the selected points and form the finite range. Injectivity follows from
  the bijection. For coverage, pull back an arbitrary point in the second
  locus and reuse the rational conjugator from the first system. For
  separation, a rational conjugator in the second system already conjugates
  the preimages, by `conjugation_iff`.
* `reindexRows` starts with representatives in every row, a central row $d$
  and a row-indexed choice of regular source points $P$. It chooses one
  system per row and compares it with the chosen system at $d$ whenever
  $P(d)$ and the point in that row admit common conjugators. Elsewhere
  it can keep the original system. Each comparison comes from `reindex`.
  To start from the newly chosen system at $d$, compose with the inverse
  central comparison. Any comparison supplies a diagram at $d$ by repeating
  its first parameter. Joint conjugation of $P(d)$ with itself gives equal
  points by injectivity of scalar extension, so the composition preserves
  the asserted geometric relation.
