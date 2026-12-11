# The global metaplectic correspondence of Flicker and Kazhdan at the finite places

The module `Langlands.Covering.KazhdanPatterson.KPGlobalLiftStatement` states
`KPGlobalLiftStatement`, the Theorem of §28 of Flicker and Kazhdan, *Metaplectic
correspondence*, for the number field Kazhdan–Patterson cover of `GL_r`, `r ≥ 2`, at the finite
places. Take a cuspidal automorphic representation `π` of `GL_r(𝔸_K)` that is spherical at the
infinite places, metic at every finite place, and essentially square-integrable at three finite
places, one of them supercuspidal. Then `π` is the lift at every finite place of a discrete
automorphic representation of the cover, and that discrete representation is unique. The module
also defines the local and global lifting relations that the statement uses. It does not prove
the statement. All declarations are in the namespace `Langlands.KazhdanPatterson`.

## Setting

The global setting is that of `Langlands.Covering.KazhdanPatterson.KPThetaFiniteComponentStatement`.

- `K` is a number field in `Type` with the instance `[CompactSpace (AdeleQuotient K)]`, the
  compactness of `𝔸_K/K`. This holds for every number field. The Library's statements about
  cuspidal realizations take it as an instance argument, for example
  `Langlands.Global.Factors.CuspidalPairPoleStatement`.
- `n` is a positive integer (`[NeZero n]`), and `K` contains a primitive `n`-th root of unity
  (`hζ`). The rank is `r = r' + 1` with `0 < r'`, so `r ≥ 2`. The index `r'` is the one used by
  `CuspidalOperatorRealization K r'`, which realizes representations of `GL_{r'+1}`.
- `D₀ = WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs` is the adelic cover
  `G̃(𝔸_K)` with parameter `c : ℤ`, an extension of `GL_r(𝔸_K)` by `μ_n(K)`. The premise
  `hcoeff` makes each kernel homomorphism `ρ w` send every torus defect to the inverse of the
  place pairing `WeilHilbertSymbol.kpNumberFieldPlacePairing hζ w`, so the local factors are the
  covers of Kazhdan and Patterson. Under `hcoeff` and `hTor`,
  `σ = WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor` lifts
  `GL_r(K)` to the cover. The local extensions carry topologies making them topological groups.
  The lifted levels are open at almost all places, and the projections are local homeomorphisms.
- `ε : μ_n(K) →* ℂˣ` is an injective character.
- `e v : FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion`, for every finite
  place `v`, is a ring isomorphism that is continuous in both directions and is the identity on
  `K`. The general linear side of the Library uses the completion `FiniteCompletion K v`, and
  `FiniteLocalGL K r v` is `GL_r` over it. The local covers use the completion
  `(HeightOneSpectrum.adicAbv K v).Completion`. A representation `τ` of `GL_r` of the second
  model becomes one of the first as `τ ∘ GL_r(e v)`, written
  `MonoidHom.comp τ (Matrix.GeneralLinearGroup.map (e v).toRingHom)`.
- `ν` is a nonzero finite measure on the automorphic quotient
  `KPAutomorphicQuotient D₀ σ = Ã_G σ(GL_r(K)) \ G̃(𝔸_K)`, invariant under right translations
  (`hν : IsKPQuotientRightInvariant D₀ σ ν`). The space `L²`, the right regular representation,
  discrete automorphic representations and local components in `L²` are those of
  `Langlands.Covering.KazhdanPatterson.KPAdelicDiscreteSpectrum`.

At a finite place `v`, `K_v = (HeightOneSpectrum.adicAbv K v).Completion`, with the local-field
instances made local as in `KPThetaFiniteComponentStatement`. The local cover with parameter `c`
is `WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ` (module
`Langlands.Covering.KazhdanPatterson.KPFinitePlaceLocalCover`), and
`φ_v = WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs` identifies the factor at `v`
of the adelic cover with it. The coefficient character at `v` is
`kpFinitePlaceCoefficientCharacter hζ v ε hε`, the faithful character `ε ∘ ι_v⁻¹` of `μ_n(K_v)`.

## The local cover in twisted form

The local lifting relation `IsKPCharacterLift` of `Langlands.Covering.KazhdanPatterson.KPCharacterLift`
is formulated for covers given by a cocycle of the form `K · (det, det)^c`, namely
`K.pointwiseMul (determinantTwist H c)`.

- `kpFinitePlaceTwistedCocycle hζ v c hc ρ` is the local cover with parameter `0`,
  `WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 hc ρ`, multiplied pointwise by
  `determinantTwist (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v) c`. Here
  `kpFinitePlaceHilbertPairing` is the Hilbert pairing of Kazhdan and Patterson at `v`, the
  inverse of the arithmetic norm-residue pairing.
- `kpFinitePlaceTwistedCocycle_apply` proves that this cocycle has the same values as the local
  cover with parameter `c`. The proof unfolds `steinbergKPCocycle`, `powerBruhatKPCocycle_apply`
  and `determinantTwist_apply`; the twist with exponent `0` is trivial.
- `kpFinitePlaceTwistedCoverEquiv hζ v c hc ρ` is the resulting isomorphism of extensions. It is
  `NormalizedTwoCocycle.MapData.equivOfEquivs` with the identities of the group and of the
  coefficients and the trivial cochain, so it is the identity of the underlying sets.
- `kpFinitePlaceTwistedAdelicEmbedding hζ v c hc ρ hJ s hs` is this isomorphism followed by
  `WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding`, the inclusion of the local cover at `v` in
  the adelic cover through `φ_v⁻¹`.

## Local components of the cuspidal representation

`S : CuspidalOperatorRealization K r'` realizes an irreducible cuspidal automorphic
representation `π` of `GL_r(𝔸_K)`. The module declares, as local instances, the additive group
structures of the Library's function spaces, as the Library's modules on operator realizations do.

- `IsCuspidalRealizationLocalComponent S v τ`, for a representation `τ` of
  `FiniteLocalGL K (r' + 1) v`: some intertwining map from `τ` to
  `S.realization.localRepresentation v` (the restriction of `S` to `GL_r(K_v)`) is nonzero, and
  `CompactSplitting.isotypicPart τ (S.realization.localRepresentation v)`, the sum of the ranges
  of all intertwining maps from `τ`, is the whole space. When `π = ⊗'_w π_w` and `τ` is
  irreducible and admissible, this says that `τ` is isomorphic to `π_v`. This explanation is not
  proved in the module.
- `IsCuspidalRealizationSphericalAtInfinity S`: some nonzero function in the space of `S` is
  fixed by `S.realization.compactRepresentation k` for every `k` in the standard maximal compact
  subgroup `standardInfiniteCompact K (r' + 1)` of `GL_r(K ⊗ ℝ)`. This says that every archimedean
  component `π_w` has a nonzero vector fixed by the standard maximal compact subgroup.

## Metic representations

- `IsKPMeticRepresentation n π`, for a representation `π` of `GL_r(F)` over a nonarchimedean
  local field `F`: for some composition `B` of `r` with blocks `r_1, …, r_l` there are irreducible
  essentially square-integrable representations `ρ_i` of `GL_{r_i}(F)`
  (`JacquetLanglands.IsEssentiallySquareIntegrable`), with central characters `ω_{ρ_i}` trivial
  on the `n`-th roots of unity of `F`, such that `π` is equivalent to the normalized parabolic
  induction `ρ_1 × ⋯ × ρ_l`. The product is `T.normalizedProductInduced B ρ` for the topological
  data `T = LocalFieldData.ofInstances F`, as in
  `Langlands.AllFieldBZ.Representation.Induction.BlockFactors`.
- `IsKPMeticLocalComponent n S v (e v)`: some `τ` on `GL_r(K_v)` satisfies
  `IsKPMeticRepresentation n τ`, and `τ ∘ GL_r(e v)` is the local component of `S` at `v`
  (`IsCuspidalRealizationLocalComponent`).

Flicker and Kazhdan call an admissible representation metic if every subquotient has nonzero
trace against some test function that has a matching function on the cover (§27.3). For a
representation induced from an irreducible elliptic representation `(ρ_i)` of a Levi subgroup,
they state in §27.3 that it is metic if and only if the central character of each `ρ_i` is trivial
on `μ_n`. Their introduction describes the metic representations in this form: unitarily induced
from `⊗ σ_i ν^{s_i}` with square-integrable `σ_i` whose central characters are trivial on `μ_n`.
The predicate is this criterion. It applies to the local components of a cuspidal
representation. These are irreducible and generic. By Zelevinsky's theorem, as Flicker and
Kazhdan use it in the proof of the Theorem of §28, such a component is a product of essentially
square-integrable representations. This is not proved in the module.

## Lifting

- `IsKPFinitePlaceLocalLift hζ v c hc ρ hJ s hs ε hε τt τ`, for a representation `τt` of the
  twisted form of the local cover and a representation `τ` of `GL_r(K_v)`: there are local
  splitting data `D_v : LocalSplitData` for the twisted form such that
  - the isomorphism `φ_v` followed by the inverse of `kpFinitePlaceTwistedCoverEquiv` is a
    homeomorphism from the factor at `v` of the adelic cover, with its given topology, to the
    twisted form with the topology `D_v.topology`; and
  - `IsKPCharacterLift (kpFinitePlace_natCast_ne_zero v)
    (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 hc ρ)
    (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v) c D_v
    (kpFinitePlaceCoefficientCharacter hζ v ε hε) τt τ` holds. This relation contains the
    irreducibility of both representations, the action of `μ_n(K_v)` on `τt` through the
    coefficient character, admissibility, and Zou's character identity (3.2).

  The homeomorphism condition determines the topology `D_v.topology`, as the transport of the
  topology of the factor at `v`. The existential quantifier over `D_v` therefore only asks that
  this topology comes from local splitting data.
- `IsKPFinitePlaceGlobalLift hζ v c hc ρ hJ s hs ε hε e ν hν S V`, for a subspace `V` of
  `Lp ℂ 2 ν`: there are `τt` and `τ` such that `τt` is a local component of `V` along
  `kpFinitePlaceTwistedAdelicEmbedding` (`IsKPL2RightTranslationIsotypic ν hν τt _ V`),
  `τ ∘ GL_r(e v)` is the local component of `S` at `v`, and `τt` lifts to `τ`
  (`IsKPFinitePlaceLocalLift`).
- `IsKPFinitePlaceEllipticComponent hζ v c hc ρ hJ s hs ε hε ν hν V`: there are `τt` and `τ` such
  that `τt` is a local component of `V` along the same embedding, `τt` lifts to `τ`, and `τ` is
  essentially square-integrable.

## The statement

`KPGlobalLiftStatement` quantifies over the setting above. Its premises are:

- `0 < r'`, the data `c`, `hc`, `ρ`, `J`, `hJ`, `s`, `hs` of the adelic cover, `hcoeff` and
  `hTor`, the topologies of the local extensions with the instances `IsTopologicalGroup`, the
  openness of the lifted levels at almost all places, and the local homeomorphism property of
  the projections;
- an injective character `ε` of `μ_n(K)`, and the ring isomorphisms `e v`, continuous in both
  directions and the identity on `K`;
- a right invariant measure `ν` on the automorphic quotient with `ν ≠ 0` and `IsFiniteMeasure ν`;
- `S : CuspidalOperatorRealization K r'` with `CuspidalPairPoles.IsTrivialOnSplitCentre S` (the
  functions in `S` are invariant under the positive real scalar matrices at the infinite places),
  `IsCuspidalRealizationSphericalAtInfinity S`, and `IsKPMeticLocalComponent n S v (e v)` at
  every finite place `v`;
- an injective map `u : Fin 3 → HeightOneSpectrum (𝓞 K)`, three distinct finite places, and at
  each `u i` a representation `τ` of `GL_r(K_{u i})` with `τ ∘ GL_r(e (u i))` the local
  component of `S`, `τ` irreducible and essentially square-integrable, and `τ` supercuspidal
  (`GeneralLinear.IsSupercuspidal`) when `i = 0`.

Its conclusion: there is a subspace `V` of `Lp ℂ 2 ν` such that

1. `IsKPDiscreteAutomorphicRepresentation ν hν ε V`: `V` is a discrete automorphic
   representation of the cover, genuine for `ε`;
2. `V` lifts to `π` at every finite place: `IsKPFinitePlaceGlobalLift … S V` for all `v`;
3. every discrete automorphic representation `V'` genuine for `ε` that lifts to `π` at all but
   finitely many finite places (`∀ᶠ v in cofinite`) and whose components at `u 0` and `u 1` are
   elliptic (`IsKPFinitePlaceEllipticComponent`) is equal to `V`.

## Comparison with the source

Flicker and Kazhdan (§28) denote by `π` and `π̃` discrete series representations of `G(𝔸)` and
`G̃(𝔸)` with elliptic components at two places `u`, `u'`. They say that `π̃` lifts (quasi-lifts)
to `π` if `π̃_v` corresponds to `π_v` for all (almost all) places `v`. Their Theorem reads: "If `π`
is metic cuspidal with elliptic components at the three places `u, u', u''`, then there is a
unique discrete-series representation `π̃` of `G̃(𝔸)` which lifts to `π`. Any discrete-series `π̃'`
which quasi-lifts to `π` is equal to `π̃`." The statement differs from the Theorem as follows.
None of the explanations below is proved in the module.

- **Finite places.** The statement asserts lifting only at the finite places. The module does not
  formulate the correspondence at the infinite places. Flicker and Kazhdan treat those places in
  §19, where they lift the representations induced from discrete series of Levi subgroups.
- **Spherical at infinity.** Flicker and Kazhdan require `π` to be metic at every place. At an
  infinite place this is a real condition: at a complex place the characters of `ℂˣ` from which a
  component is induced must be trivial on `μ_n(ℂ)`. Without a condition at the infinite places
  the existence claim would go beyond the source. The statement therefore assumes that `π` is
  spherical at the infinite places. A spherical generic unitary irreducible
  representation of `GL_r(K_w)` at an infinite place `w` is induced from unramified characters,
  which are trivial on the roots of unity, so it is metic in the sense of the introduction of
  Flicker and Kazhdan. The assumption is stronger than the source's, and the statement covers
  only these `π`.
- **A supercuspidal component.** Flicker and Kazhdan state (§28, before the Theorem) that when `π`
  has no supercuspidal component their argument uses an Assertion: the conclusion of Theorem 18
  without a supercusp form. They do not prove the Assertion; they write that it is likely to follow
  from work in progress of Arthur. The premise that `π_{u 0}` is supercuspidal restricts the
  statement to the case that they prove without it.
- **Elliptic components.** A representation is elliptic if its character is not identically zero
  on the elliptic regular set (§17). For `π` the statement asks for irreducible essentially
  square-integrable components at `u 0`, `u 1`, `u 2`. The components of a cuspidal `π` are
  generic, and in the proof of the Theorem Flicker and Kazhdan deduce from this that the elliptic
  ones are discrete series. For `V'` the statement replaces the condition "elliptic at `u`, `u'`"
  by `IsKPFinitePlaceEllipticComponent` at `u 0` and `u 1`: the component lifts to an essentially
  square-integrable representation. By the Theorem of §26, which bijects the square-integrable
  representations of the cover and of `GL_r`, such a component is essentially square-integrable
  and hence elliptic. So the uniqueness clause is asserted for fewer `V'` than in the source.
- **Equality of subspaces.** The conclusion `V' = V` is an equality of subspaces of `L²`. It
  includes multiplicity one, as the source's last claim does: Remark (2) after the Theorem says
  that this claim combines the multiplicity one theorem for `G̃(𝔸)` and the rigidity theorem for
  `G(𝔸)`.
- **The space `L²`.** As in `KPAdelicDiscreteSpectrum`, the discrete representations are closed
  irreducible subspaces of `L²(Ã_G σ(GL_r(K)) \ G̃(𝔸_K))`, without a fixed central character. A lift
  `π̃` of `π` has central character `ω̃` with `ω̃(s(zⁿ)) = ω(z)` (introduction of Flicker and
  Kazhdan). On `Ã_G`, generated by the `n`-th powers of the elements over `A_G`, it is therefore
  the central character of `π` on `A_G`. The premise `IsTrivialOnSplitCentre S` makes this
  trivial, so the lift can occur in this `L²`; twisting by a power of `|det|` reduces to this
  case. The measure `ν` is any nonzero finite right invariant measure. Scaling `ν` does not change
  the lattice of closed invariant subspaces, and `ν ≠ 0` excludes the zero space.
- **The local relation.** The local correspondence of §26 is a character identity (26.1).
  `IsKPCharacterLift` is Zou's form (3.2) of it. Zou's Remark 3.1 drops the central character
  restriction of Flicker and Kazhdan and checks that (3.2) agrees with their form when the
  restriction holds.
- **The covers.** Flicker and Kazhdan define covers `G̃_m` by the cocycles
  `σ_m(g, g') = σ(g, g') (det g, det g')^m` (§2). The parameter `c` of the Library's cover plays
  the role of `m`. The local factor at `v` is identified with the twisted form
  `σ^{(0)} · (det, det)^c` by `kpFinitePlaceTwistedCoverEquiv` and `φ_v`.
- **No condition relating `n` and `r`.** Flicker and Kazhdan prove their results that rely on the
  trace formula when `(n, N) = 1`, where `N` is the least common multiple of the composite
  integers at most `r` (introduction). The restriction comes from the transfer of orbital
  integrals of unit elements. Flicker's later paper derives that transfer in general (Appendix,
  "On the transfer sign of endo-lifting"), and with it the metaplectic correspondence. The
  statement has no such condition.
- **Number fields.** Flicker and Kazhdan work over a global field; the statement is for number
  fields.

## Sources and provenance

- Y. Z. Flicker and D. A. Kazhdan, *Metaplectic correspondence*, Publ. Math. IHÉS 64 (1986),
  53–110, registered source `flicker-kazhdan-1986-metaplectic-correspondence`,
  [DOI 10.1007/BF02699192](https://doi.org/10.1007/BF02699192). PDF page numbers count from one;
  PDF page = printed page − 52.
  - Introduction, printed p. 54 (PDF p. 2): the restriction `(n, N) = 1`, the central character
    relation `ω(z) = ω̃(s(zⁿ))`, and the description of metic representations.
  - §2, printed p. 58 (PDF p. 6): the covers `G̃_m`.
  - §17, printed p. 80 (PDF p. 28): the definition of elliptic representations.
  - §18, printed pp. 81–82 (PDF pp. 29–30): Theorem 18 and its Corollary, the simple trace
    formula with a supercusp form.
  - §19, printed p. 83 (PDF p. 31): the archimedean places.
  - §26, printed pp. 95–96 (PDF pp. 43–44): the local correspondence by the character relation
    (26.1) and the bijection of square-integrable representations.
  - §27.3, printed p. 103 (PDF p. 51): the definition of metic representations and the criterion
    for representations induced from elliptic ones.
  - §28, printed pp. 104–106 (PDF pp. 52–54): the convention on `π`, `π̃`, lifting and
    quasi-lifting, the Assertion, the Proposition, the Theorem with its Remarks, and its proof.
- Y. Z. Flicker, *On the symmetric square. Unit elements*, Pacific J. Math. 175 (1996), no. 2,
  507–526, doi:10.2140/pjm.1996.175.507, registered source
  `flicker-1996-symmetric-square-unit-elements`. Appendix, "On the transfer sign of
  endo-lifting", printed pp. 520–522: the transfer of unit elements without the restriction
  `(n, N) = 1` and its consequence for the metaplectic correspondence.
- J. Zou, *Local metaplectic correspondence and applications*, Math. Z. 305 (2023), article 43,
  doi:10.1007/s00209-023-03368-6, registered source `zou-2023-local-metaplectic-correspondence`.
  §3.1, "Page 9 of 33": the relation (3.2). "Page 10 of 33": Remark 3.1.

The statement follows the Theorem of §28 of Flicker and Kazhdan. The restriction to the finite
places, the sphericity at the infinite places, the supercuspidal component, the reading of
elliptic components of `V'`, the quotient by `Ã_G` with the premise `IsTrivialOnSplitCentre`, and
the measure `ν` are derived choices, explained in the comparison above.
