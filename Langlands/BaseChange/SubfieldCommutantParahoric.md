# The parahoric subgroup of the group of `E`-linear elements of `GL_n(F)`

`Langlands.BaseChange.SubfieldCommutantParahoric` proves
`subfieldCommutantParahoric : SubfieldCommutantParahoricStatement`, together with the lemmas it
collects.

## Setting

`F` is a non-archimedean local field (`[ValuativeRel F] [TopologicalSpace F]
[IsNonarchimedeanLocalField F]`, integers `𝒪[F]`, residue field `𝓀[F]` with `q` elements) and
`E/F` is a finite extension that is itself a non-archimedean local field. The ring
isomorphism `φ : subfieldIntegers F E ≃+* 𝒪[E]` with
`algebraMap 𝒪[E] E (φ a) = a` identifies the integral closure of `𝒪[F]` in `E` with the integers
of `E`. As in `Langlands.BushnellKutzko.SplitTypeJacquet.CentralizerChain`, this is how the
two descriptions of the integers of `E` are matched. `e = subfieldRamificationIndex F E` and
`f = subfieldResidueDegree F E` are the ramification index and residue degree of `E/F`.

`E` acts `F`-linearly on `F^n` (`[Module E (Fin n → F)]`, `[IsScalarTower F E (Fin n → F)]`),
`n' = dim_E F^n`, and `G' = subfieldCommutant F E n` is the subgroup of `E`-linear elements
of `GL_n(F)`, and `subfieldLinearMap g` is `g ∈ G'` as an `E`-linear endomorphism of `F^n`
(both from `Langlands.BaseChange.SubfieldCommutantGroup`). `𝓛` is an `𝒪[F]`-lattice
chain in `F^n` (the Library's `LatticeChain`) normalized by `E^×`: every
`subfieldUnits F E (F^n) a`, `a ∈ E^×`, lies in `𝓛.stabilizer`. Then `𝓛` is also a chain over
the integers of `E` (`LatticeChain.subfieldChain`, transported to `𝒪[E]` by the Library's
`centralizerChain φ hφ 𝓛 hE`). The unit group of `𝓛` is `𝓛.unitFiltration 0`.

`J0 K (blkOf B)` is the standard parahoric subgroup of `GL_N(K)` attached to a block shape
`B` of `N` (`BlockShape N`): integral matrices whose entries below the diagonal blocks lie in
the maximal ideal, with integral inverse. `compositionChain hϖ B` is the lattice chain of `B`,
whose unit group is `J0 F (blkOf B)` (both from `Langlands.BaseChange.CompositionParahoric`),
and `repeatShape α e n hN`, written `α^e`, is the block shape `α` repeated `e` times
(`Langlands.BaseChange.RepeatedBlockShape`).

## Statement

`SubfieldCommutantParahoricStatement` (universes of `F` and `E`) is the conjunction of the
following.

1. Let `𝓛` be an `𝒪[F]`-lattice chain in `F^n` normalized by `E^×`. Then there are a group
   isomorphism `θ : G' ≃* GL_{n'}(E)` and a block shape `α'` of `n'` with `t'` blocks with the
   following properties:
   - `t' e` is the period of `𝓛`;
   - for `0 ≤ i < t'`, the layer `𝓛_{t'-1-i} / 𝓛_{t'-i}` has `q^{f α'_i}` elements (blocks
     are numbered from `0`);
   - an element `g ∈ G'` lies in the unit group of `𝓛` exactly when `θ g ∈ J0 E (blkOf α')`;
   - `det_F g = N_{E/F}(det_E(θ g))` for every `g ∈ G'`, where `N_{E/F}` is `Algebra.norm F`
     applied to units;
   - there is an `E`-basis `B` of `F^n` such that `θ g` is the matrix of the `E`-linear map `g`
     in `B` (`Matrix.toLin B B (θ g) = subfieldLinearMap g`) for every `g ∈ G'`.
2. Let `ϖ` be a uniformizer of `F`, `n = m + 1`, `α` a block shape of `s` with `e s = m + 1`,
   and suppose that `E^×` normalizes the composition chain of `α^e`. Then there are
   `θ : G' ≃* GL_{n'}(E)` and a block shape `α'` of `n'` with the following properties:
   - `α'` has as many blocks as `α`;
   - `f α'_i = α_i` for every block `i`;
   - an element `g ∈ G'` lies in `J0 F (blkOf α^e)` exactly when `θ g ∈ J0 E (blkOf α')`;
   - `det_F g = N_{E/F}(det_E(θ g))` for every `g ∈ G'`;
   - there is an `E`-basis `B` of `F^n` such that `θ g` is the matrix of `g` in `B` for every
     `g ∈ G'`.

The isomorphism `θ` of both parts is `commutantCoordinates φ hφ 𝓛 hE` and `α'` is
`commutantShape φ hφ 𝓛 hE`. Part 1 collects `length_commutantShape_mul`,
`natCard_layer_commutantShape`, `toLin_mem_unitFiltration_zero_iff`, `det_eq_map_norm_det` and
`exists_basis_toLin_commutantCoordinates`. Part 2 collects `length_commutantShape_repeatShape`,
`residueDegree_mul_commutantShape_size`, `mem_J0_repeatShape_iff`, `det_eq_map_norm_det` and
`exists_basis_toLin_commutantCoordinates`.

The module also proves the following:

- `toLin_mem_unitFiltration_iff`: an `E`-linear element of `GL_n(F)` lies in a unit filtration
  group of an `𝒪[F]`-chain exactly when the corresponding `E`-linear automorphism lies in the
  same group of a chain over a ring of scalars of `E` with the same lattices;
- `layerDim 𝓛 hE i`, the dimension of the layer `i` of the chain over `subfieldIntegers F E`
  over its residue field, with `finite_layer` and `layerDim_pos`;
- `residueDegree_mul_layerDim`: for the composition chain of `α^e` and `0 ≤ i < t` (`t` the
  number of blocks of `α`), `f · layerDim i = α_{t-1-i}`;
- `one_le_ramificationIndex`: `e ≥ 1` when `e s = m + 1`.

## Proof

The chain over `𝒪[E]` has the same lattices as `𝓛`. Its layers are vector spaces over the
residue field of `E`. Choosing a basis of each layer `i` for `0 ≤ i < t'` (`t'` the period of the
chain over `𝒪[E]`) and lifting them, the Library's `adaptedBasis` gives a basis of `F^n` over
`E` adapted to the chain, with `Σ_i dim(layer i) = n'`. The layer dimensions in reversed order
form the block shape `α' = commutantShape` (`sum_layerDim`), and `commutantEquiv` numbers the
basis vectors so that those of layer `i` form the block `t' - 1 - i`. In these coordinates
`stdToAut` (Library, `LayerCoordinates`) maps `GL_{n'}(E)` isomorphically onto the `E`-linear
automorphisms of `F^n`, and a matrix lies in `J0 E (blkOf α')` exactly when its automorphism
lies in the unit group of the chain over `𝒪[E]` (`stdToAut_mem_unitFiltration_zero_iff`). The
isomorphism `θ` is `subfieldCommutantEquiv` (from `SubfieldCommutantGroup`) followed by the
inverse of `stdToAut`. Since `stdToAut` sends a matrix to its `Matrix.toLin` in the adapted basis
`coordBasis` (`coe_stdToAut`), `θ g` is the matrix of `subfieldLinearMap g` in that basis
(`toLin_commutantCoordinates`); this is the last property of both parts.

Part 1. Membership in the unit group is the same over `𝒪[F]` and over `𝒪[E]` because the
lattices coincide (`toLin_mem_unitFiltration_iff`, from the Library's
`mem_unitFiltration_restrictScalars_iff`). The period of the chain over `𝒪[E]` is that of
`subfieldChain` (`centralizerChain_period`), and multiplying by `e` gives the period of `𝓛`
(`SubfieldChainConjugacy.subfieldChain_period_mul_ramification`). A layer over the residue field
of `E` of dimension `d` has `q^{f d}` elements
(`SubfieldStandardChain.natCard_layer_eq_pow_finrank`). The determinant: by
`det_subtype_eq_map_norm` the `F`-determinant of `g ∈ G'` is the norm of the `E`-determinant of
the `E`-linear automorphism, and that automorphism is `Matrix.toLin` of `θ g` in the adapted
basis, whose determinant is `det (θ g)` (`LinearMap.det_toLin`).

Part 2. Apply part 1 to the composition chain of `α^e`, whose unit group is
`J0 F (blkOf α^e)` (`toLin_mem_unitFiltration_zero_compositionChain_iff`) and whose period is
the number `e t` of blocks of `α^e`. Hence `t' e = e t`, and `t' = t` since `e ≥ 1`. For
`0 ≤ i < t`, the layer `i` of the composition chain has `q^{(α^e)_{et-1-i}}` elements
(`SubfieldStandardChain.natCard_layer_compositionChain`), and `et - 1 - i` lies in the last
copy of `α`, where `(α^e)_{(e-1)t + j} = α_j` (`size_repeatShape`). Comparing with
`q^{f · layerDim i}` and using `q ≥ 2` gives `f · layerDim i = α_{t-1-i}`; since
`α'_i = layerDim(t - 1 - i)`, this is `f α'_i = α_i`.

## Relation to the source

In Waldspurger's VI 1 (printed p. 883), `F'/F` is a finite extension of degree dividing `n`,
`G' = GL(n', F')`, and an `F`-linear isomorphism `ψ : F'^{n'} → F^n` compatible with the
lattice chains defines an embedding `i_ψ : G' → G = GL_n(F)`. Its displayed subgroup identity
with `d' = 0` and `e' = 1` reads `i_ψ(I_{α,G'}) = i_ψ(G') ∩ I_{(fα)^e,G}` for `α ∈ P(n')`.

Waldspurger's lemma VI 3 (proof, printed pp. 884–885) identifies `F'^{n'}` with `F^n` and `G'`
with a subgroup of `G` through `ψ`. It has `β = α^e` and a chain `g L^β_{i,G}` normalized by
`F'^×`, where `F'` (the module's `E`) has ramification index `e` and residue degree `f`. In (5) it
writes `g L^β_{i,G} = g' L^{α'}_{i,G'}` with `g' ∈ G'` and `α' ∈ P(n')`. For
`i ∈ {1, …, t/e}` it computes `α_i = dim_{𝔽_q}(L^β_{t/e-i,G} / L^β_{t/e-i+1,G})` and
`α'_i = dim_{𝔽_{q'}}(L^{α'}_{t/e-i,G'} / L^{α'}_{t/e-i+1,G'})`, and concludes from
`dim_{𝔽_q} 𝔽_{q'} = f` that `α = f α'`. In the source `t` is the number of blocks of
`β = α^e`; in this page `t` is the number of blocks of `α`, the source's `t/e`. The source's
`α_1, …, α_{t/e}` (numbered from `1`) are the module's `α_0, …, α_{t-1}`, and for the source's
block `i` the layer `t/e - i` of the source is the module's layer `t - 1 - (i - 1)`.

In the module, `G'` is realized as the `E`-linear elements of `GL_n(F)`. Let `B` be the
`E`-basis of the last property of each part, and let `ψ_B : E^{n'} → F^n` be the `E`-linear
isomorphism sending the `j`-th standard basis vector to `B j`. The induced embedding
`i_{ψ_B} : GL_{n'}(E) → GL_n(F)`, `h ↦ ψ_B ∘ h ∘ ψ_B^{-1}`, has image `G'` and satisfies
`i_{ψ_B}(θ g) = g` for `g ∈ G'`. So `θ` is the inverse of `i_{ψ_B}` on its image, and `i_{ψ_B}`
goes from `GL_{n'}(E)` to `GL_n(F)`, in the direction of the source's `i_ψ`. The basis `B` is
built from a basis adapted to the given chain (see the proof), so `ψ_B` depends on the chain,
whereas Waldspurger fixes one `ψ` compatible with the complete chains in VI 1. Part 2 states
`i_{ψ_B}(J0 E (blkOf α')) = J0 F (blkOf α^e) ∩ G'` with `α = f α'`. This is the source's
`i_ψ(I_{α',G'}) = I_{α^e,G} ∩ i_ψ(G')` for the coordinates `ψ_B` adapted to the composition
chain of `α^e`, with `I_{α',G'} = J0 E (blkOf α')` and `I_{α^e,G} = J0 F (blkOf α^e)`. The
determinant identity
`det_F(i_{ψ_B}(h)) = N_{E/F}(det_E h)` gives, after applying a character `ε` of `F^×`, the
identity `ε ∘ det_G(i_ψ(g)) = ε' ∘ det_{G'}(g)` with `ε' = ε ∘ N_{F'/F}` displayed in the proof
of lemma VI 4 (printed pp. 885–886).

The proof of lemma VI 4 uses `I_{α^e,G} ∩ i_ψ(G') = i_ψ(I_{α',G'})` in the volume of the
quotient double cosets, which involves the ratio `mes(I_{α^e,G}) / mes(I_{α',G'})`, and its
reciprocal `mes(I_{α',G'}) / mes(I_{α^e,G})` in the factor relating the test functions
`f^{d,e}_α ∘ i_ψ` and `f^{d,1}_{α'}`.

The module is algebraic. It makes no statement about the topologies of `G'` and
`GL_{n'}(E)`, and it does not transport Haar measures or orbital integrals from `G'` to
`GL_{n'}(E)`.

## Source

J.-L. Waldspurger, *Sur les intégrales orbitales tordues pour les groupes linéaires : un lemme
fondamental*, Canad. J. Math. 43 (1991), VI 1 (the embedding `i_ψ`, printed p. 883), VI 3
(the end of the proof of the lemma, printed pp. 884–885) and VI 4 (the proof of the lemma,
printed pp. 885–886).

- `waldspurger-1991-integrales-orbitales-tordues-lemme-fondamental`, SHA-256
  `7062af2fff5b23d7d215c7ce9fcdf01741867ddd9cabf2ba07b130263aa2fab1`.
