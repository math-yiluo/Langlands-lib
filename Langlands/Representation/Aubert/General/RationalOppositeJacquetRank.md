# Opposite Jacquet modules preserve the Aubert rank

`Langlands.Representation.Aubert.General.RationalOppositeJacquetRank`

Notation is that of `RationalJacquetRank`. `G` is a connected reductive group
over a nonarchimedean local field, `K` is a set of simple roots, `M_K` is the
standard Levi subgroup and `L_K` is the standard Levi scheme. `ζ` is a standard
cocharacter of `K`, and `P̄ = M_K ⋉ Ū` is the opposite parabolic subgroup it
defines (`opposite_isSemidirectDecomposition`).

> **`rationalOppositeJacquet_rank`.** If `X` has finite length and rank `t`
> (`rationalAubertRank`), then the normalized Jacquet module `r_{P̄}(X)`,
> pulled back along `leviRationalPointHomeomorph i ν K` to a representation of
> `L_K(k)`, has finite length and rank `t` for `L_K`.

This is the opposite-parabolic counterpart of `rationalStandardJacquet_rank`.
Both feed the comparison of the Aubert functor with Jacquet functors in AGIKMS,
Theorem B.2.3 (Appendix B, pp. 158–159), where the opposite parabolic `P̄`
appears.

## Proof outline

Finite length is `canonicalOppositeJacquet_preservesFiniteLength`, transported by
`SmoothRep.pullbackFunctor_preservesFiniteLength`. For the rank, the step on
`L_K(k)` is the one used for the standard parabolic. An irreducible
subquotient of the pullback lies in a cuspidal series of `L_K` at some `J'`
(`rationalAubertSeries_exists`). `leviChart_series` turns this into a cuspidal
presentation inside `M_K` at the image `J ⊆ K` of `J'`, with `|J| = |J'|`. What
remains is the statement on `G`:

* **`rationalAubertRank_oppositeJacquet_series_card`.** Suppose `X` has rank
  `t` and `τ` is an irreducible subquotient of `r_{P̄}(X)`. If `τ` is also a
  subquotient of `i^{M_K}_{M_{K,J}} σ` for an irreducible cuspidal
  representation `σ` of the standard sub-Levi of `J ⊆ K`, then `|J| = t`.

The proof moves everything to a standard parabolic by conjugation.

* Take a lift `n` of the longest representative of `K` for the canonical
  Coxeter system (`canonicalCoxeterSystem`), and let `K*` be the associated
  subset. Conjugation by `n` carries `M_{K*}`, `P_{K*}` and `U_{K*}` to `M_K`,
  `P̄` and `Ū` (`associatedOpposite_mem_of_pointRootSigns`).
* `oppositeJacquet_conjugation_subquotient`, through
  `jacquetConjugationIsoApp`, makes the conjugate of `τ` a subquotient of the
  standard Jacquet module `r_{P_{K*}}(X)`.
* Write `J` as the image of `J* ⊆ K*` under `associatedFinsetEquiv`. Inside the
  Levi subgroups, conjugation matches the standard subgroups of `J*` with those
  of `J`:
  - `associatedFinset_restricted_mem` and `associatedFinset_conjugation_mem` do
    this for the parabolic and unipotent subgroups, from
    `associatedRestrictedParabolic_unipotent_mem`;
  - `associatedFinset_rootAssociation` and `rootAssociation_levi_mem` do it for
    the Levi subgroups, using the root association by `n`.
* `associatedFinset_conjugation_cuspidal` shows that the conjugate of `σ` is
  irreducible and cuspidal on the sub-Levi of `J*`, by
  `isLeviCuspidal_conjugation`.
* `leviInduction_conjugation_subquotient` shows that the conjugate of `τ` is a
  subquotient of the induction of that conjugate inside `M_{K*}`. It is a
  general statement for any `g` that matches sub-Levis inside two standard
  Levis, proved with `GroupTransport.inductionIsoApp`.
* `rationalAubertRank_jacquet_series_card` for `K*` gives `|J*| = t`, and
  `|J| = |J*|` (`card_associatedFinsetEquiv`).

Two lemmas in `Langlands.SmoothRep` hold for arbitrary topological groups.
`SmoothRep.pullbackTransIso` identifies pullback along a composite equivalence
with the iterated pullback. `SmoothRep.isIrreducible_pullback` says that
pullback along a continuous group equivalence preserves irreducibility.
`conjugation_subgroupOf_levi_mem` and `conjugation_subgroupEquiv_trans` record
how conjugation acts on the sub-Levis. Because these identifications are proved
once for abstract groups and then applied, Lean's kernel never has to unfold
the conjugation equivalences on the rational points themselves.

## Sources

- A.-M. Aubert, *Dualité dans le groupe de Grothendieck de la catégorie des
  représentations lisses de longueur finie d'un groupe réductif p-adique*,
  Trans. AMS 347 (1995), Notation 1.6; Erratum, Trans. AMS 348 (1996), p. 4687.
- AGIKMS, *Local intertwining relations and co-tempered A-packets of classical
  groups*, arXiv:2410.13504v3, Appendix B, Theorem B.2.3, pp. 158–159.
