# Flicker's global metaplectic correspondence for the cover of `GL_2`

The module `Langlands.Covering.KazhdanPatterson.KPRankTwoGlobalCorrespondenceStatement` states
`KPRankTwoGlobalCorrespondenceStatement`, the global Theorem of §5.3 of Flicker, *Automorphic
forms on covering groups of GL(2)*, together with part (a) of its Corollary, for the number field
Kazhdan–Patterson cover of `GL_2` with twist `0`. It is stated at the finite places and for
cuspidal representations of `GL_2(𝔸_K)`. Take a cuspidal automorphic representation `π` of
`GL_2(𝔸_K)` that is spherical at the infinite places and metic at every finite place. Then `π` is
the lift at every finite place of a discrete automorphic representation of the cover, and every
discrete automorphic representation of the cover that lifts to `π` at almost all finite places is
that one. The module does not prove the statement. Its only declaration is in the namespace
`Langlands.KazhdanPatterson`.

## Setting

The setting is that of `Langlands.Covering.KazhdanPatterson.KPGlobalLiftStatement`, whose page
describes it in full, with the rank `r = 2` (`r' = 1`) and the twist `c = 0`:

- a number field `K` in `Type` with `[CompactSpace (AdeleQuotient K)]`, a positive integer `n`
  (`[NeZero n]`) such that `K` contains a primitive `n`-th root of unity (`hζ`);
- the adelic cover `D₀ = WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs`
  of `GL_2`, built from the Steinberg groups of `SL_3` at the places of `K`, the premise `hcoeff`
  that makes its local factors the covers of Kazhdan and Patterson, and the rational lift
  `σ = WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ 0 hc ρ hJ s hs hcoeff hTor`;
- topologies on the local extensions making them topological groups, with the lifted levels open
  at almost all places and the projections local homeomorphisms;
- an injective character `ε : μ_n(K) →* ℂˣ`;
- ring isomorphisms `e v : FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion`,
  continuous in both directions and the identity on `K`, between the completion used by the
  general linear side of the Library and the one used by the local covers;
- a nonzero finite measure `ν` on `KPAutomorphicQuotient D₀ σ = Ã_G σ(GL_2(K)) \ G̃(𝔸_K)`,
  invariant under right translations (`hν : IsKPQuotientRightInvariant D₀ σ ν`).

The space `L²` and the discrete automorphic representations
`IsKPDiscreteAutomorphicRepresentation ν hν ε V` (closed irreducible invariant subspaces of the
genuine part of `L²` for `ε`) are those of
`Langlands.Covering.KazhdanPatterson.KPAdelicDiscreteSpectrum`. The predicates on `π` and the
lifting relation are those of `KPGlobalLiftStatement`:

- `CuspidalPairPoles.IsTrivialOnSplitCentre S`: the functions in `S` are invariant under the
  positive real scalar matrices at the infinite places;
- `IsCuspidalRealizationSphericalAtInfinity S`: some nonzero vector of `S` is fixed by the
  standard maximal compact subgroup at the infinite places;
- `IsKPMeticLocalComponent n S v (e v)`: the local component of `S` at the finite place `v` is
  equivalent to a product `ρ_1 × ⋯ × ρ_l` of irreducible essentially square-integrable
  representations whose central characters are trivial on the `n`-th roots of unity;
- `IsKPFinitePlaceGlobalLift hζ v 0 hc ρ hJ s hs ε hε e ν hν S V`: some local component of `V`
  at `v` lifts, in the sense of Zou's character relation (3.2), to the local component of `S`
  at `v`.

## The statement

`KPRankTwoGlobalCorrespondenceStatement` quantifies over the setting above. Its premises are:

- the data `hc`, `ρ`, `J`, `hJ`, `s`, `hs` of the adelic cover, `hcoeff` and `hTor`, the
  topologies of the local extensions with the instances `IsTopologicalGroup`, the openness of the
  lifted levels at almost all places, and the local homeomorphism property of the projections;
- an injective character `ε` of `μ_n(K)`, and the ring isomorphisms `e v`, continuous in both
  directions and the identity on `K`;
- a right invariant measure `ν` on the automorphic quotient with `ν ≠ 0` and `IsFiniteMeasure ν`;
- `S : CuspidalOperatorRealization K 1`, realizing a cuspidal automorphic representation `π` of
  `GL_2(𝔸_K)`, with `CuspidalPairPoles.IsTrivialOnSplitCentre S`,
  `IsCuspidalRealizationSphericalAtInfinity S`, and `IsKPMeticLocalComponent n S v (e v)` at
  every finite place `v`.

Its conclusion: there is a subspace `V` of `Lp ℂ 2 ν` such that

1. `IsKPDiscreteAutomorphicRepresentation ν hν ε V`: `V` is a discrete automorphic
   representation of the cover, genuine for `ε`;
2. `V` lifts to `π` at every finite place: `IsKPFinitePlaceGlobalLift … S V` for all `v`;
3. every discrete automorphic representation `V'` genuine for `ε` that lifts to `π` at all but
   finitely many finite places (`∀ᶠ v in cofinite`) is equal to `V`.

The statement has the form of `KPCuspidalGlobalCorrespondenceStatement` for `r = 2` and `c = 0`.
It differs in two ways. It has no premise relating `n` to the rank: for `r = 2` and `c = 0`,
Mezo's Assumption 1 says that `n` is odd. Its uniqueness clause asserts that the subspaces are
equal, not only equivalent. Unlike `KPGlobalLiftStatement`, it has no premise on the local
components of `π` at chosen places.

## Comparison with the source

Flicker writes `L(μ, G̃)` for the space of square-integrable genuine automorphic forms on the
cover with central character `μ`. `L_0(μ, G̃)` is its subspace of cusp forms, and
`L_1(μ, G̃)` is the subspace of residues of Eisenstein series in the orthogonal complement of
`L_0(μ, G̃)` (§3.1). A constituent `π̃ = ⊗ π̃_v` of `L_0 ⊕ L_1` corresponds to an automorphic
representation `π = ⊗ π_v` of `GL_2(𝔸)` if `π̃_v` corresponds to `π_v` at every place `v`
(§5.0, Definition 2), the local correspondence being Definition 1 (see
`KPRankTwoLocalCorrespondenceStatement`). The Theorem of §5.3 reads: "Every irreducible
admissible genuine automorphic representation `π̃` of `G̃(𝔸)` corresponds to an irreducible
admissible automorphic representation `π` of `G(𝔸)`. The correspondence is one-to-one and its
image consists of all `π = ⊗ π_v` such that `π_v` has even central character for all `v` and
such that if `π_v = π(ν'_1, ν'_2)` then both `ν'_1` and `ν'_2` are even." Here a character is
even when it is trivial on the `n`-th roots of unity. Remark (i) after the Theorem says that
cuspidal representations `π` are obtained from cuspidal representations `π̃`. Part (a) of the
Corollary says that both multiplicity one and strong multiplicity one hold in
`L_0(μ, G̃) ⊕ L_1(μ, G̃)`.

The statement differs from the Theorem as follows. None of the explanations below is proved in
the module.

- **The cover.** Flicker uses Kubota's cocycle. Flicker and Kazhdan say that their twist `m` is
  `0` in Flicker's paper (*Metaplectic correspondence*, printed p. 109), and Kazhdan and Patterson
  say that for `r = 2` their cocycle is a simpler version of Kubota's (*Metaplectic forms*, §0.1,
  printed p. 41). The statement therefore uses the Library's cover with `c = 0`, with the
  convention for the Hilbert symbol of `KPGlobalLiftStatement`. Flicker fixes `n ≥ 2`; the
  statement allows every positive `n`.
- **Cuspidal `π` only.** The statement concerns the part of the image formed by cuspidal
  representations of `GL_2(𝔸_K)`, which are realized by `CuspidalOperatorRealization`. The
  statement does not assert that `V` is cuspidal (remark (i)), and it does not include the
  description of the representations of the cover that correspond to residual or continuous
  spectrum representations of `GL_2(𝔸_K)` (remarks (ii) and (iii)) or part (b) of the Corollary.
- **The image condition at the finite places.** The local components of a cuspidal
  representation of `GL_2` are generic. Such a component is either essentially
  square-integrable or an irreducible principal series `π(ν'_1, ν'_2)`. For it,
  `IsKPMeticLocalComponent` says exactly what Flicker's condition says: in the first case the
  central character is trivial on `μ_n`; in the second case `ν'_1` and `ν'_2` are trivial on
  `μ_n`.
- **Finite places and sphericity at infinity.** The statement asserts lifting only at the finite
  places, and it assumes that `π` is spherical at the infinite places instead of imposing
  Flicker's condition there. The reasons are those of `KPGlobalLiftStatement`: the condition is a
  real one at a complex place, and a spherical generic unitary component at an infinite place is
  induced from unramified characters, which are trivial on the roots of unity. The assumption is
  stronger than Flicker's, so the statement covers fewer `π`.
- **The local relation.** Flicker's Definition 1 consists of a character identity, written with
  his map `g ↦ g̃` and discriminant factor, and the relation `μ'(z) = μ(zⁿ)` of central
  characters. `IsKPFinitePlaceGlobalLift` uses Zou's character relation (3.2), as in
  `KPGlobalLiftStatement`, without a condition on central characters. In the existence clause
  this asks less of `V` than Flicker's correspondence.
- **The uniqueness clause.** For `V'` the statement asks for the character relation at all but
  finitely many finite places, whereas Flicker's correspondence asks for Definition 1 at every
  place. The uniqueness clause therefore applies to more `V'` than "the correspondence is
  one-to-one". Flicker's Corollary deduces multiplicity one and strong multiplicity one on the
  cover from the injectivity of the correspondence and the same two properties for `GL_2`.
  Applying strong multiplicity one to `V` and `V'` requires `V'_v ≅ V_v` at almost all `v`.
  This follows from the character relation alone if a genuine irreducible representation of
  the local cover is determined by its character values at the elements `x*`. Those values
  determine the character on the whole regular set when the character of a genuine
  representation vanishes at every regular element outside the centre of the inverse image of
  its centralizing torus, and that centre lies over `n`-th powers. Multiplicity one then turns
  the equivalence of `V'` and `V` into the equality `V' = V` of subspaces.
- **The space `L²`.** As in `KPAdelicDiscreteSpectrum`, the discrete representations are closed
  irreducible subspaces of `L²(Ã_G σ(GL_2(K)) \ G̃(𝔸_K))`, on which the positive real scalars act
  trivially. Flicker's spaces carry a fixed central character `μ`; the statement does not fix a
  central character. The premise `IsTrivialOnSplitCentre S` makes `π` trivial on the positive
  real scalars. The measure `ν` is any nonzero finite right invariant measure; scaling `ν`
  changes neither the closed invariant subspaces nor the lifting relation.

## Sources and provenance

- Y. Z. Flicker, *Automorphic forms on covering groups of GL(2)*, Invent. Math. 57 (1980),
  no. 2, 119–182, doi:10.1007/BF01390092. Source `flicker-1980-covering-groups-gl2`; the PDF
  page is the printed page minus 118.
  - §0.1, printed p. 123: `n ≥ 2`, the number field containing a primitive `n`-th root of unity.
  - §0.2, printed pp. 124–125: Kubota's cocycle.
  - §3.1, printed pp. 156–157: the spaces `L(μ, G̃)`, `L_0(μ, G̃)` and `L_1(μ, G̃)`.
  - §5.0, printed pp. 171–172: Definitions 1 and 2 of the local and global correspondence.
  - §5.2, printed p. 174: even characters.
  - §5.3, printed pp. 179–180: the Theorem, remarks (i)–(iii) and the Corollary, with the
    deduction of part (a) from the one-to-one correspondence.
- Y. Z. Flicker and D. A. Kazhdan, *Metaplectic correspondence*, Publ. Math. IHÉS 64 (1986),
  53–110. Source `flicker-kazhdan-1986-metaplectic-correspondence`. Printed p. 109: `m = 0` in
  Flicker's paper, and the local results with the identity of trace formulas give the global
  correspondence for `GL(2)` of Flicker's §5.
- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984).
  Source `kazhdan-patterson-1984-metaplectic-forms`. §0.1, printed p. 41: for `r = 2` the
  cocycle is a simpler version of Kubota's.
- P. Mezo, *Comparisons of general linear groups and their metaplectic coverings II*, Represent.
  Theory 5 (2001), 524–580. Source `mezo-2001-comparisons-metaplectic-II`. §2, printed
  pp. 526–527: Assumption 1.
- J. Zou, *Local metaplectic correspondence and applications*, Math. Z. 305 (2023), article 43,
  doi:10.1007/s00209-023-03368-6. Source `zou-2023-local-metaplectic-correspondence`. §3.1,
  "Page 9 of 33": the character relation (3.2).
