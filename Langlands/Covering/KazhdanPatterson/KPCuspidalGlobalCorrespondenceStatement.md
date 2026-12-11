# Mezo's global metaplectic correspondence for cuspidal representations

The module `Langlands.Covering.KazhdanPatterson.KPCuspidalGlobalCorrespondenceStatement` states
`KPCuspidalGlobalCorrespondenceStatement`, part (iii) of Theorem 13.1 of Mezo, *Comparisons of
general linear groups and their metaplectic coverings II*, for the number field Kazhdan–Patterson
cover of `GL_r`, `r ≥ 2`, at the finite places. Suppose the order `n` of the cover and its twist
`c` satisfy Mezo's Assumption 1. Take a cuspidal automorphic representation `π` of `GL_r(𝔸_K)`
that is spherical at the infinite places and metic at every finite place. Then `π` is the lift at
every finite place of a discrete automorphic representation of the cover. Every discrete
automorphic representation of the cover that lifts to `π` at almost all finite places is
equivalent to that one. The module also defines Assumption 1 and the equivalence of two discrete
automorphic representations. It does not prove the statement. All declarations are in the
namespace `Langlands.KazhdanPatterson`.

## Setting

The setting is that of `Langlands.Covering.KazhdanPatterson.KPGlobalLiftStatement`, whose page
describes it in full:

- a number field `K` in `Type` with `[CompactSpace (AdeleQuotient K)]`, a positive integer `n`
  (`[NeZero n]`) such that `K` contains a primitive `n`-th root of unity (`hζ`), and the rank
  `r = r' + 1` with `0 < r'`;
- the adelic cover `D₀ = WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs` with
  parameter `c : ℤ`, the premise `hcoeff` that makes its local factors the covers of Kazhdan and
  Patterson, and the rational lift
  `σ = WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor`;
- topologies on the local extensions making them topological groups, with the lifted levels open
  at almost all places and the projections local homeomorphisms;
- an injective character `ε : μ_n(K) →* ℂˣ`;
- ring isomorphisms `e v : FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion`,
  continuous in both directions and the identity on `K`, between the completion used by the
  general linear side of the Library and the one used by the local covers;
- a nonzero finite measure `ν` on `KPAutomorphicQuotient D₀ σ = Ã_G σ(GL_r(K)) \ G̃(𝔸_K)`,
  invariant under right translations (`hν : IsKPQuotientRightInvariant D₀ σ ν`).

The space `L²`, the right translations `kpL2RightTranslate ν hν g` and the discrete automorphic
representations `IsKPDiscreteAutomorphicRepresentation ν hν ε V` (closed irreducible invariant
subspaces of the genuine part of `L²` for `ε`) are those of
`Langlands.Covering.KazhdanPatterson.KPAdelicDiscreteSpectrum`. The predicates on `π` and the
lifting relation are those of `KPGlobalLiftStatement`:

- `CuspidalPairPoles.IsTrivialOnSplitCentre S`: the functions in `S` are invariant under the
  positive real scalar matrices at the infinite places;
- `IsCuspidalRealizationSphericalAtInfinity S`: some nonzero vector of `S` is fixed by the
  standard maximal compact subgroup at the infinite places;
- `IsKPMeticLocalComponent n S v (e v)`: the local component of `S` at the finite place `v` is
  equivalent to a product `ρ_1 × ⋯ × ρ_l` of irreducible essentially square-integrable
  representations whose central characters are trivial on the `n`-th roots of unity;
- `IsKPFinitePlaceGlobalLift hζ v c hc ρ hJ s hs ε hε e ν hν S V`: some local component of `V` at
  `v` lifts, in the sense of Zou's character relation (3.2), to the local component of `S` at
  `v`.

## The definitions

- `KPMezoAssumptionOne n r c : Prop`, for natural numbers `n`, `r` and an integer `c`: for every
  natural number `i` with `1 < i ≤ r`, `Nat.Coprime n i` and
  `Int.gcd (n : ℤ) ((i : ℤ) * (1 + 2 * c) - 1) = 1`. This is Mezo's Assumption 1: `n` is prime
  to `i` and to `i (1 + 2c) − 1` for all `1 < i ≤ r`. The condition depends only on the residue
  of `c` modulo `n`.
- `IsKPL2UnitarilyEquivalent ν hν V V'`, for two subspaces `V`, `V'` of `Lp ℂ 2 ν`: there is a
  linear isometric equivalence `T : V' ≃ₗᵢ[ℂ] V` such that for every element `g` of the adelic
  cover and all `x`, `y` in `V'` with `y = R(g) x` one has `T y = R(g) (T x)`, where `R(g)` is
  `kpL2RightTranslate ν hν g`. For subspaces invariant under the right translations this says
  that `T` is an equivalence of unitary representations of `G̃(𝔸_K)`.

## The statement

`KPCuspidalGlobalCorrespondenceStatement` quantifies over the setting above. Its premises are:

- `0 < r'` and `KPMezoAssumptionOne n (r' + 1) c`;
- the data `hc`, `ρ`, `J`, `hJ`, `s`, `hs` of the adelic cover, `hcoeff` and `hTor`, the
  topologies of the local extensions with the instances `IsTopologicalGroup`, the openness of the
  lifted levels at almost all places, and the local homeomorphism property of the projections;
- an injective character `ε` of `μ_n(K)`, and the ring isomorphisms `e v`, continuous in both
  directions and the identity on `K`;
- a right invariant measure `ν` on the automorphic quotient with `ν ≠ 0` and `IsFiniteMeasure ν`;
- `S : CuspidalOperatorRealization K r'` with `CuspidalPairPoles.IsTrivialOnSplitCentre S`,
  `IsCuspidalRealizationSphericalAtInfinity S`, and `IsKPMeticLocalComponent n S v (e v)` at
  every finite place `v`.

Its conclusion: there is a subspace `V` of `Lp ℂ 2 ν` such that

1. `IsKPDiscreteAutomorphicRepresentation ν hν ε V`: `V` is a discrete automorphic
   representation of the cover, genuine for `ε`;
2. `V` lifts to `π` at every finite place: `IsKPFinitePlaceGlobalLift … S V` for all `v`;
3. every discrete automorphic representation `V'` genuine for `ε` that lifts to `π` at all but
   finitely many finite places (`∀ᶠ v in cofinite`) satisfies
   `IsKPL2UnitarilyEquivalent ν hν V V'`.

Unlike `KPGlobalLiftStatement`, the statement has no premise on the local components of `π` at
three chosen places, and its uniqueness clause asks for nothing at particular places of `V'`.
Instead it assumes Assumption 1, and its uniqueness clause gives equivalence rather than equality
of subspaces.

## Comparison with the source

Mezo writes `Π_disc(G̃(𝔸), t, λ)` for the irreducible genuine subrepresentations of `L²` on
which the split centre acts by `λ` and whose infinitesimal characters have imaginary parts of
norm `t`. A representation `π̃` of `G̃(𝔸)` corresponds weakly to a representation `π` of
`GL_r(𝔸)` if `tr π̃_v(f̃_v) = tr π_v(f_v)` for matching spherical functions at almost every
place `v` with `|n|_v = 1`, and corresponds to `π` if this holds for all matching functions at
every place. `π` is metic if every `π_v` is metic. Theorem 13.1 (iii) reads: "Suppose the
representation `π_0` of (ii) is cuspidal. Then there exists a unique representation
`π̃_0 ∈ Π_disc(G̃(𝔸), t, λ)` which corresponds to `π_0`. Moreover, if
`π̃_1 ∈ Π_disc(M̃(𝔸), t, λ)` and `π̃_1^{G̃}` corresponds weakly to `π_0`, then `π̃_1 = π̃_0`."
Here `π_0 ∈ Π_disc(G(𝔸), nt, λ_0)` is metic. The statement differs from the Theorem as follows.
None of the explanations below is proved in the module.

- **Assumption 1.** The premise `KPMezoAssumptionOne n (r' + 1) c` is Mezo's Assumption 1. Mezo
  takes the twist `m` with `0 ≤ m ≤ n − 1`; the premise depends only on `c` modulo `n`. For
  `n > 1` it forces `n` to be odd, hence `n ≥ 3`, and Mezo notes that then every infinite place
  of the field is complex. It also contains the restriction `(n, N) = 1` of Flicker and Kazhdan,
  where `N` is the least common multiple of the composite integers at most `r`.
- **Assumption 2.** Mezo proves Theorem 13.1 under a second assumption: the local trace formula of
  Arthur and the global invariant trace formula of Arthur hold for the covers `G̃_σ` of the
  centralizers of the semisimple elements `σ` of `GL_r(K)`. This is a hypothesis about trace
  formulas for covering groups, not about the data of the statement, and the statement does not
  carry it. It is asserted without that assumption. Li later established the invariant trace
  formula for adelic coverings of connected reductive groups over a number field (part IV, under a
  Paley–Wiener hypothesis at the real places that he states is verified for the metaplectic covers
  of `GL(n)`), and the genuine part of the invariant local trace formula for local coverings (part
  II). The module does not check that these results give Assumption 2 in the form Mezo uses.
- **Finite places and sphericity at infinity.** The statement asserts lifting only at the finite
  places, and it assumes that `π` is spherical at the infinite places instead of metic there. The
  reasons are those of `KPGlobalLiftStatement`: metic is a real condition at a complex place, and
  a spherical generic unitary component at an infinite place is induced from unramified
  characters, which are trivial on the roots of unity. The assumption is stronger than Mezo's.
- **Metic at the finite places.** Mezo calls an admissible representation metic if some matching
  functions `f̃`, `f` have `tr π_1(f) ≠ 0` for every subquotient `π_1` (part I, §3.1). The
  premise `IsKPMeticLocalComponent` is instead the criterion of Flicker and Kazhdan (§27.3) for
  representations induced from essentially square-integrable ones, as in `KPGlobalLiftStatement`,
  whose page explains why it applies to the components of a cuspidal representation.
- **The local relation.** Mezo states the correspondence as equality of traces of matching
  functions. `IsKPFinitePlaceGlobalLift` uses Zou's character relation (3.2), the form of the
  character identity (26.1) of Flicker and Kazhdan with the scalar corrected (Zou, Remark 3.1).
- **The uniqueness clause.** The statement takes `M = G` in the "Moreover" assertion and omits the
  representations `π̃_1` of proper Levi subgroups `M̃(𝔸)`. For `V'` it asks for the character
  relation at all but finitely many finite places, where Mezo's weak correspondence only compares
  traces of matching spherical functions. Mezo's conclusion `π̃_1 = π̃_0` is an identity in
  `Π_disc`; the statement asserts the equivalence `IsKPL2UnitarilyEquivalent ν hν V V'` of
  unitary representations, not the equality `V' = V` of subspaces. Mezo's introduction says that
  part (iii) implies the multiplicity one and strong multiplicity one properties for `π̃`; the
  statement asserts only strong multiplicity one, in the form of equivalence.
- **The space `L²`.** As in `KPAdelicDiscreteSpectrum`, the discrete representations are closed
  irreducible subspaces of `L²(Ã_G σ(GL_r(K)) \ G̃(𝔸_K))`, so the split centre acts trivially and
  `λ = 0`. The premise `IsTrivialOnSplitCentre S` gives `λ_0 = 0` for `π`. There is no condition
  on `t`. The measure `ν` is any nonzero finite right invariant measure; scaling `ν` changes
  neither the closed invariant subspaces nor the equivalence of two of them.
- **The covers.** Mezo's covers depend on the rank `r`, the order `n` and the twist `m` of the
  cocycle `σ_m(g, g') = σ(g, g') (det g, det g')^m` of Flicker and Kazhdan (§2). The parameter `c`
  of the Library's cover plays the role of `m`, as in `KPGlobalLiftStatement`.

## Sources and provenance

- P. Mezo, *Comparisons of general linear groups and their metaplectic coverings II*,
  Represent. Theory 5 (2001), 524–580, doi:10.1090/S1088-4165-01-00122-6, registered source
  `mezo-2001-comparisons-metaplectic-II`. PDF page numbers count from one; PDF page = printed
  page − 523.
  - Introduction, printed pp. 525–526: the discussion of Assumption 1, that it implies `n ≥ 3`
    and that the archimedean completions are then complex, and the summary of Theorem 13.1 with
    multiplicity one and strong multiplicity one.
  - §2, printed pp. 526–527: the parameters `r`, `n`, `m` of the cover, Assumption 1 and
    Assumption 2.
  - §13, printed pp. 573–574 (PDF pp. 50–51): `Π_disc`, weak correspondence and correspondence,
    metic representations, and Theorem 13.1.
- P. Mezo, *Comparisons of general linear groups and their metaplectic coverings I*, Canad. J.
  Math. 54 (2002), no. 1, 92–137, doi:10.4153/CJM-2002-004-8, registered source
  `mezo-2002-comparisons-metaplectic-I`. §3.1, printed p. 103 (PDF p. 12; PDF page = printed
  page − 91): the definition of metic representations.
- Y. Z. Flicker and D. A. Kazhdan, *Metaplectic correspondence*, Publ. Math. IHÉS 64 (1986),
  53–110, registered source `flicker-kazhdan-1986-metaplectic-correspondence`. Introduction,
  printed p. 54: the restriction `(n, N) = 1`. §2, printed p. 58: the covers `G̃_m`. §26, printed
  pp. 95–96: the character relation (26.1). §27.3, printed p. 103: the metic criterion.
- J. Zou, *Local metaplectic correspondence and applications*, Math. Z. 305 (2023), article 43,
  doi:10.1007/s00209-023-03368-6, registered source `zou-2023-local-metaplectic-correspondence`.
  §3.1, "Page 9 of 33": the relation (3.2). "Page 10 of 33": Remark 3.1.
- W.-W. Li, *La formule des traces pour les revêtements de groupes réductifs connexes. II. Analyse
  harmonique locale*, Ann. Sci. Éc. Norm. Supér. (4) 45 (2012), 787–859, registered source
  `li-2012-trace-formula-coverings-II`; abstract, printed p. 787: the genuine part of the invariant
  local trace formula.
- W.-W. Li, *La formule des traces pour les revêtements de groupes réductifs connexes. IV.
  Distributions invariantes*, Ann. Inst. Fourier 64 (2014), no. 6, 2379–2448, registered source
  `li-2014-trace-formula-coverings-IV`; abstract, printed p. 2379: the invariant trace formula for
  adelic coverings and the hypothesis at the real places.

The statement follows Theorem 13.1 (iii) of Mezo. The restriction to the finite places, the
sphericity at the infinite places, the metic criterion of Flicker and Kazhdan, the character
relation of Zou, the uniqueness up to equivalence for representations of `G̃(𝔸)` only, the
omission of Assumption 2, and the quotient by `Ã_G` with the premise `IsTrivialOnSplitCentre` are
derived choices, explained in the comparison above.
