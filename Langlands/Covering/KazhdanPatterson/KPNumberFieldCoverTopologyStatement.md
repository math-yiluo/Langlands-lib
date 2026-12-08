# Levels, splittings and topologies for the number field covers of Kazhdan–Patterson

The module `Langlands.Covering.KazhdanPatterson.KPNumberFieldCoverTopologyStatement` states the
proposition `Langlands.KazhdanPatterson.KPNumberFieldCoverTopologyStatement`. The module states
the proposition and does not prove it.

## Setting

The statements of §II of Kazhdan–Patterson in the Library, for example
`KPThetaWhittakerCriteriaStatement`, take the adelic cover
`D = WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs` of
\(\mathrm{GL}_{r}(\mathbb{A}_K)\) together with:

- kernel homomorphisms `ρ w` sending every torus defect to the inverse of the place pairing
  `WeilHilbertSymbol.kpNumberFieldPlacePairing hζ w` (hypothesis `hcoeff`);
- subgroups `J w` of \(\mathrm{SL}_{r+1}(K_w)\), equal to the integral points
  `integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings w)` at the places `w` of
  `kpNumberFieldTamePlaces n`;
- homomorphic splittings `s w` of the pushout covers `steinbergPushoutCocycle (hc w) (ρ w)` over
  `J w` (`hs`);
- topologies on the local extensions `(D.localCocycle w).Extension` making them topological
  groups, with the lifted levels `D.liftedLevel w` open at almost all places (`hOpen`) and every
  projection to the linear group a local homeomorphism (`hπ`).

## The statement

Let `K` be a number field, `n` a positive integer with `hζ : (primitiveRoots n K).Nonempty`,
`r : ℕ`, `c : ℤ`, `hc` the centrality of the Steinberg kernels at all places and `ρ` kernel
homomorphisms satisfying `hcoeff`. Let `v : HeightOneSpectrum (𝓞 K)` be a finite place and
`Dv : LocalSplitData (projection σ_v)` local splitting data for the local cover
`σ_v = WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ`. Then there exist `J`, `hJ`, `s`,
`hs` as above and a family `τ` of topologies on the local extensions of `D` such that

- every `τ w` makes the local extension a topological group;
- for all but finitely many `w`, the lifted level `D.liftedLevel w` is open for `τ w`;
- for every `w`, the projection of the local extension to the linear group is a local
  homeomorphism for `τ w`;
- `WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs`, the identification of the local
  extension of `D` at `v` with the extension of `σ_v`, is a homeomorphism from `τ (.inl v)` to
  the topology `Dv.topology`.

The last clause lets a given smooth representation of the local cover at `v`, for the topology of
`Dv`, be seen as a representation of the local factor at `v` of a number field cover, for the
same topology.

## Mathematical origin

Kazhdan and Patterson (*Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §0.1, Proposition 0.1.2,
p. 42, and p. 43) topologize the local covers by a splitting over an open compact subgroup. At the
places prime to `n` the splitting can be taken over the integral points. In §0.2 (pp. 49–50) they
form the restricted product of the local covers with respect to the splittings over the integral
points. They divide it by the central families of roots of unity whose product is one, which
identifies the copies of \(\mu_n\) at the different places; the quotient is the adelic cover. In
the Library, `D.quotientCoverEquiv` (`RestrictedProductCocycleData.quotientCoverEquiv`)
identifies the quotient of the restricted product `D.RestrictedLocalCovers` by the kernel of
`D.coverMap`, the central families of total coefficient one, with `D.cocycle.Extension`.

The proposition isolates an input of the proof of Corollary II.2.6 (§II.2, p. 127), which Kazhdan
and Patterson deduce from Theorems II.2.5 and I.3.5. Theorem II.2.5 concerns the local components
of a global representation of the adelic cover. To apply it to the given local exceptional
representation at `v`, the local cover at `v`, with its topology, is identified with the factor
at `v` of the adelic cover. The source leaves this identification implicit. The homeomorphism
clause supplies it, so that the given smooth local representation enters the deduction unchanged.

Mathematically the data can be constructed place by place, as follows.

- At the places of `kpNumberFieldTamePlaces n`, `J w` is the group of integral points and `s w`
  the splitting of Proposition 0.1.2. The topology `τ w` is the one defined by the corresponding
  splitting of the general-linear cover over \(\mathrm{GL}_r(\mathcal{O}_w)\) (the construction of
  `Langlands.Covering.KazhdanPatterson.LocalSplitTopology`), for which the lifted level is open.
- At the other places, `J w` and `s w` are auxiliary data in the special-linear pushout (for
  instance the trivial subgroup with the trivial splitting). The general-linear level of the
  restricted product there is the identity subgroup (`adelicTameLinearLevel`). At such a finite
  place the topology is defined by a splitting of the general-linear cover over some open compact
  subgroup, which exists by Proposition 0.1.2 and is unrelated to that level.
- At the archimedean places the local cover carries its topology as a covering group.
- At `v` one transports the topology of `Dv` instead. This changes the conditions at one place
  only, which is compatible with the clause on almost all places.

This module does not carry out this construction.
