# Filtrations whose graded pieces are linked by a nilpotent endomorphism

The module `Langlands.Representation.Filtration.CentralDifferenceChain` proves a
bound on intertwiners out of a filtered representation. Let \(A\) be a
representation of a monoid over a field \(k\), with an `ObjectRepFiltration`
\(0=F_0\le F_1\le\dots\le F_m=A\), and let \(N:A\to A\) be an intertwiner with
\(N(F_{i+1})\le F_i\) for all \(i\).

- `le_range_of_step`: for submodules indexed by \(\mathbb N\), if
  \(F_0=0\) and \(F_{i+1}\le F_i+N(F_{i+2})\) whenever \(i+2\le m\), then
  \(F_i\le\operatorname{range}N\) for \(i+1\le m\).
- `surjective_of_ne_zero`: a nonzero intertwiner between two representations
  isomorphic to a representation \(S\) whose endomorphisms are scalars is
  surjective. Conjugated by the isomorphisms it is a nonzero scalar.
  `iso_inv_hom_apply` and `iso_hom_inv_apply` evaluate composites of an
  isomorphism with its inverse.
- `Langlands.CentralEigenspaceSplitting.gradedProjection_eq_zero_iff`: the projection \(F_{j+1}\to F_{j+1}/F_j\)
  kills exactly \(F_j\).
- `step_le_sup_map`: if the graded pieces \(i\) and \(i+1\) are isomorphic to
  such an \(S\) and \(N(F_{i+2})\not\le F_i\), then
  \(F_{i+1}\le F_i+N(F_{i+2})\). The map \(F_{i+2}/F_{i+1}\to F_{i+1}/F_i\)
  induced by \(N\) is obtained from the factorization lemma
  `exists_comp_eq_of_comp_eq_zero`; it is nonzero, hence surjective.
- `step_le_range`: if all graded pieces are isomorphic to \(S\) and
  \(N(F_{i+2})\not\le F_i\) for every \(i\) with \(i+2\le m\), then every
  \(F_i\) with \(i+1\le m\) lies in the range of \(N\).
- `topProjection` is the quotient map from \(A\) onto its top graded piece
  \(A/F_{m}\) of a filtration of length \(m+1\); it is surjective with kernel
  \(F_m\) (`topProjection_surjective`, `topProjection_eq_zero_iff`).
- `rank_intertwiningMap_le_top`: if every intertwiner from \(A\) to \(\pi\)
  vanishes on the step below the top, the rank of these intertwiners is at most
  the rank of the intertwiners from the top graded piece to \(\pi\).
- `rank_intertwiningMap_le_of_chain` combines these. If every intertwiner to
  \(\pi\) kills the range of \(N\), \(N\) lowers the filtration by one step, all
  graded pieces are isomorphic to \(S\) whose endomorphisms are scalars, and no
  induced map between consecutive pieces vanishes, then the intertwiners from
  \(A\) to \(\pi\) have rank at most that of the intertwiners from the top graded
  piece to \(\pi\).

## Use

In the application \(N=\rho(z)-c\) for an element \(z\) of the centre acting on
every graded piece by the scalar \(c\); an intertwiner to a representation on
which \(z\) acts by \(c\) kills the range of \(N\).

## Provenance

This is elementary linear algebra on finite filtrations, derived from the
Library's `ObjectRepFiltration` interface and the factorization lemma of
`Filtration.IntertwiningRankFiltrationBound`.
