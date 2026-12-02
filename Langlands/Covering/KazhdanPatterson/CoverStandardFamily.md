# The standard parabolic family of a cover of GL indexed by simple roots

Module `Langlands.Covering.KazhdanPatterson.CoverStandardFamily`.

For a central extension \(\widetilde G\) of \(G=\mathrm{GL}_r(F)\) by the
\(n\)-th roots of unity of a nonarchimedean local field \(F\), this module
indexes the covered standard parabolic subgroups, their covered Levi
subgroups and their lifted unipotent radicals by subsets of the simple
roots, in the form used by the general parabolic adapters of
`Langlands.Representation.Aubert.General.Parabolic`. It defines the
normalized parabolic induction and Jacquet functors between two covered
standard Levi subgroups, cuspidality on a covered standard Levi, and
the condition that an element of the cover lifts a permutation matrix.
Besides these definitions it proves the inclusions between the members
of the family and the Levi decompositions that the functors use. It
states no theorem about representations.

## Hypotheses

The definitions of the subgroups `kpStandardParabolic` and
`kpStandardLevi`, and `KPWeylAssociate`, take only

- `F` with `[Field F]`,
- `r n : ℕ` and `σ : CentralTwoCocycle (GeneralLinear r F)
  (rootsOfUnity n F)`, the cover \(\widetilde G=\)`σ.Extension` with
  projection `NormalizedTwoCocycle.Extension.projection σ`.

Everything from `kpStandardUnipotent` on also takes the instances
`[ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]`,
an open local splitting `D : LocalSplitData (projection σ)`, whose
topology `D.topology` is the topology of the cover, and
`hn : (n : F) ≠ 0`, which gives the canonical splittings of unipotent
radicals (`blockUnipotentSplitting`, module
`Langlands.Covering.KazhdanPatterson.BlockUnipotentLifts`). Statements
about closedness and the functors use `D.topology` explicitly or through
`letI`, because `σ.Extension` also carries a product topology as a
global instance.

## Indexing by simple roots

The simple roots of \(\mathrm{GL}_r\) are indexed by `Fin (r - 1)`, the
root \(e_i-e_{i+1}\) by `i`. A standard Levi subgroup is determined by
the set `I : Finset (Fin (r - 1))` of simple roots it contains.

- `kpRootShape r I : BlockShape r` is the block shape whose interior
  cuts are the positions outside `I`, the inverse of
  `BlockShape.leviRootSubsetEquiv r` (module
  `Langlands.Representation.Aubert.RootSubsetExpansion`).
  `kpRootShape_cuts` computes its cuts as `Iᶜ`, and
  `leviRootSubsetEquiv_kpRootShape` and
  `kpRootShape_leviRootSubsetEquiv` are the two round trips.
- `kpRootShape_cuts_subset`: for `J ⊆ I` the cuts of the shape of `I`
  are among those of `J`.
- `leviSubgroup_kpRootShape_mono`, `parabolic_kpRootShape_mono`: for
  `J ⊆ I`, over any commutative ring, the standard Levi and the standard
  parabolic subgroup of `GL_r` of shape `kpRootShape r J` lie in those of
  shape `kpRootShape r I`. `unipotentSubgroup_kpRootShape_anti`: the
  unipotent radical of shape `kpRootShape r I` lies in that of shape
  `kpRootShape r J`. The proofs apply
  `mem_leviSubgroup_iff_blockIndex` with
  `Aubert.blockIndex_eq_of_cuts_subset`, and
  `Aubert.parabolic_le_of_cuts_subset` and
  `Aubert.unipotentSubgroup_le_of_cuts_subset`.

## The covered standard subgroups

- `kpStandardParabolic σ I`: the full preimage \(\widetilde P_I\) in
  `σ.Extension` of the standard parabolic subgroup
  `(kpRootShape r I).parabolic F`.
- `kpStandardLevi σ I`: the covered standard Levi
  \(\widetilde M_I\), the full preimage `leviPreimage (kpRootShape r I) σ`
  of the standard Levi subgroup. `mem_kpStandardLevi` and
  `mem_kpStandardParabolic` unfold membership to membership of the
  projection.
- `kpStandardLevi_mono`, `kpStandardParabolic_mono`: for `J ⊆ I`,
  \(\widetilde M_J\le\widetilde M_I\) and
  \(\widetilde P_J\le\widetilde P_I\), as preimages of the inclusions
  in `GL_r`.
- `kpStandardUnipotent σ D hn I`: the lifted unipotent radical
  \(\widetilde U_I\), the radical `U` of the covered standard parabolic
  `kpParabolicTriple σ D hn (kpRootShape r I)` (module
  `Langlands.Covering.KazhdanPatterson.GenuineParabolicFunctors`), that
  is, the image of the unipotent radical of shape `kpRootShape r I`
  under its canonical splitting.
- `kpParabolicTriple_P` and `kpParabolicTriple_M`: the parabolic and the
  Levi of that triple are `kpStandardParabolic σ I` and
  `kpStandardLevi σ I`, by definition.
- `kpStandard_isSemidirectDecomposition σ D hn I`:
  \(\widetilde P_I=\widetilde M_I\ltimes\widetilde U_I\) in the sense of
  `Aubert.General.IsSemidirectDecomposition`. It is the general lemma
  `ClosedSemidirect.Triple.isSemidirectDecomposition` below, applied to
  `kpParabolicTriple`.
- `kpStandardUnipotent_isClosed`, `kpStandardLevi_isClosed`,
  `kpStandardParabolic_isClosed`: the three subgroups are closed for
  `D.topology`, from the closedness fields of the triple.
- `kpStandard_isSemidirectDecomposition_inLevi σ D hn I K`, for
  `K : Finset I`, and `kpStandard_isSemidirectDecomposition_of_subset
  σ D hn hIK`, for `hIK : I ⊆ K`: the decomposition read inside a
  larger covered Levi, \(\widetilde P_I\cap\widetilde M_K=\widetilde
  M_I\ltimes(\widetilde U_I\cap\widetilde M_K)\), as subgroups of
  \(\widetilde M_K\) by `Subgroup.subgroupOf`. The first form indexes
  the smaller set through `Aubert.General.leviIndex`, as the general
  cuspidality predicates do; the second takes any subset. Both are the
  general lemma `IsSemidirectDecomposition.subgroupOf_of_levi_le` below.
- `kpStandardUnipotent_anti σ D hn hJI`: for `J ⊆ I`,
  \(\widetilde U_I\le\widetilde U_J\). The canonical splitting of the
  larger radical \(U_J\) restricts to a splitting of \(U_I\) lying over
  the inclusion, so by the uniqueness field `uniq` of
  `blockUnipotentSplitting` it is the canonical splitting of \(U_I\);
  hence every element of \(\widetilde U_I\) is a value of the splitting
  of \(U_J\).

## Two general lemmas

- `Aubert.General.IsSemidirectDecomposition.subgroupOf_of_levi_le`: if
  `P = M ⋉ U` in a group `H` and `M ≤ L`, then
  `P.subgroupOf L = M.subgroupOf L ⋉ U.subgroupOf L`. Normality is
  inherited, and the Levi component of an element of `P ∩ L` is its
  Levi component in `P`, which lies in `M ≤ L`.
- `ClosedSemidirect.Triple.isSemidirectDecomposition`: the subgroups
  `T.P`, `T.M`, `T.U` of a closed Levi decomposition
  `T : ClosedSemidirect.Triple G` satisfy
  `IsSemidirectDecomposition T.P T.M T.U`. Normality of `U` in `P` comes
  from `P = M U` and the normalizing field, the complement property from
  `M ∩ U = 1` and `P = M U`.

## Functors between covered standard Levis

For subsets `I ⊆ K` of simple roots the functors use the decomposition
of `kpStandard_isSemidirectDecomposition_of_subset` inside the closed
subgroup \(\widetilde M_K\) with the topology `D.topology`, local
compactness from `D.locallyCompactSpace` and the nonarchimedean group
structure from `D.nonarchimedeanGroup`.

- `kpLeviInduction σ D hn hIK`, for `hIK : I ⊆ K`, is
  `Aubert.General.leviNormalizedInductionFunctor`: normalized smooth
  parabolic induction
  \(i^{K}_{I}\colon\mathrm{Alg}\,\widetilde M_I\to\mathrm{Alg}\,
  \widetilde M_K\) along
  \(\widetilde P_I\cap\widetilde M_K\), the inducing representation
  being inflated from \(\widetilde M_I\) and multiplied by the square root
  of the modulus of \(\widetilde U_I\cap\widetilde M_K\). It goes from
  `SmoothRep.{0, uF, uV} ℂ (kpStandardLevi σ I)` to
  `SmoothRep.{0, uF, max uF uV} ℂ (kpStandardLevi σ K)`. For
  `K = Finset.univ` the target group is the full preimage of
  \(\mathrm{GL}_r(F)\).
- `kpLeviJacquet σ D hn hJK`, for `hJK : J ⊆ K`, is
  `Aubert.General.leviNormalizedJacquetFunctor`: the normalized Jacquet
  functor \(r^{K}_{J}\colon\mathrm{Alg}\,\widetilde M_K\to\mathrm{Alg}\,
  \widetilde M_J\), the coinvariants of
  \(\widetilde U_J\cap\widetilde M_K\) twisted by the inverse square
  root of the modulus. It keeps the carrier universe.
- `IsKPStandardCuspidal σ D hn I ρ`, for a smooth representation `ρ` of
  \(\widetilde M_I\): for every proper subset `J ⊂ I`, the normalized
  Jacquet module `(kpLeviJacquet σ D hn _).obj ρ` is a subsingleton,
  that is, zero. Neither irreducibility, admissibility nor genuineness
  is part of the predicate.

Bernstein and Zelevinsky, *Induced representations of reductive p-adic
groups. I*, §2.3, printed p. 446 (PDF p. 7), define for standard
subgroups \(M\le N\) the normalized functors \(i_{N,M}\) and
\(r_{M,N}\), and in §2.4, printed pp. 446–447 (PDF pp. 7–8), call a
representation of \(M\) quasicuspidal when \(r_{L,M}\) kills it for
every standard \(L<M\), and cuspidal when it is moreover admissible.
`IsKPStandardCuspidal` is their quasicuspidality for covered Levis; its
name follows `Aubert.General.IsLeviCuspidal` (module
`Langlands.Representation.Aubert.General.SupportCategory`), which
imposes the same condition. Kaplan and Szpruch, *A note on the
representation theory of central extensions of reductive p-adic groups*,
§3, printed pp. 4367–4369 (PDF pp. 6–8), transfer these functors and
the theory of Bernstein and Zelevinsky to finite central extensions.
Kaplan, Lapid and Zou, *Classification of irreducible representations
of metaplectic covers of the general linear group over a
non-archimedean local field*, §5.1, printed pp. 1067–1068 (PDF
pp. 27–28), use them for the covers of \(\mathrm{GL}_r\), with Jacquet
functors between covered standard Levis indexed by compositions.

## Lifts of permutation matrices

- `KPWeylAssociate σ I J g` holds when `projection σ g` is the
  permutation matrix `permutation r F w` of some `w : Equiv.Perm (Fin r)`.
  The root sets `I` and `J` do not enter the definition: the condition
  that conjugation by `g` carries \(\widetilde M_I\) onto
  \(\widetilde M_J\) is imposed separately wherever the predicate is
  used, as in the association of cuspidal pairs, and the two arguments give the predicate the shape
  `Finset ι → Finset ι → G → Prop` of the association relations of the
  general cuspidal-support adapters (for example
  `Aubert.General.IsInSupportCategory`).
- `KPWeylAssociate.inv`, `KPWeylAssociate.mul`, `KPWeylAssociate.one`:
  the inverse of a lift of a permutation matrix lifts the inverse
  permutation, a product of lifts lifts the product, and `1` lifts the
  identity.

Bernstein and Zelevinsky, §2.6, printed p. 447 (PDF p. 8), represent
the Weyl group by elements of the normalizer of the maximal split torus
and set \(W(M,N)=\{w\in W\mid w(M)=N\}\); for \(\mathrm{GL}_r\) the
permutation matrices are such representatives, and Kaplan, Lapid and
Zou, §4.1, printed p. 1063 (PDF p. 23), identify the Weyl group with the
group of permutation matrices. Conjugation on \(\widetilde G\) factors
through \(G\) because the kernel is central, so any lift of a
permutation matrix represents the Weyl element in the cover.

## Sources

- I. N. Bernstein and A. V. Zelevinsky, *Induced representations of
  reductive p-adic groups. I*, Ann. Sci. École Norm. Sup. (4) 10 (1977),
  §§2.3–2.6, printed pp. 446–447 (PDF pp. 7–8).
- E. Kaplan and D. Szpruch, *A note on the representation theory of
  central extensions of reductive p-adic groups*, Comm. Algebra 51
  (2023), §3, printed pp. 4367–4369 (PDF pp. 6–8).
  [DOI 10.1080/00927872.2023.2209647](https://doi.org/10.1080/00927872.2023.2209647)
- E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible
  representations of metaplectic covers of the general linear group
  over a non-archimedean local field*, Represent. Theory 27 (2023),
  §4.1, printed pp. 1061–1063 (PDF pp. 21–23), and §5.1, printed
  pp. 1067–1068 (PDF pp. 27–28).
  [DOI 10.1090/ert/659](https://doi.org/10.1090/ert/659)
