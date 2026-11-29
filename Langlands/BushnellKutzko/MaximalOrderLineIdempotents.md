# Line idempotents of a maximal centralizer order

Let `[𝔄, n, r, β]` be a pure stratum in `A = End_F(V)`, `E = F[β]` (the Library's
`elementAlgebra S.b`), `B = End_E(V)` and `𝔅 = 𝔄 ∩ B` (the Library's
`centralizerLattice S.chain S.b 0`). When the lattice chain of `𝔄` has period `e(E | F)`, the
lattices of the chain form a chain of period one over `𝔬_E` and `𝔅` is a maximal
`𝔬_E`-order in `B`. The module `Langlands.BushnellKutzko.MaximalOrderLineIdempotents` defines
the projections onto the lines of an `E`-basis of `V`, introduces the structure
`IsLineDecomposition` recording the properties of these projections and of a uniformizer of `E`
that are used for maximal orders, and proves that such a decomposition exists
(`Stratum.exists_isLineDecomposition`).

## Definitions

### Projections and matrix units of a basis

For a basis `w : Module.Basis (Fin n) E V` of a vector space over a field `E`:

- `lineProjection w i : End_E(V)` is `v ↦ w_i^*(v) w_i`, the projection onto `E w_i` along the
  other basis vectors;
- `basisMatrixUnit w i j : End_E(V)` is `v ↦ w_j^*(v) w_i`, the matrix unit of the basis.

For a field extension `E/F` and an `E`-vector space `V` viewed over `F`:

- `endRestrictScalars F : End_E(V) →+* End_F(V)` is restriction of scalars, as a ring
  homomorphism;
- `lineIdempotent F w i` and `lineMatrixUnit F w i j` are `lineProjection w i` and
  `basisMatrixUnit w i j` viewed as `F`-linear endomorphisms.

### Line decompositions

`IsLineDecomposition S hε t`, for a stratum `S = [𝔄, n, r, β]`, a complete family `ε` of
orthogonal idempotents of `A` indexed by `Fin R` (`hε : CompleteOrthogonalIdempotents ε`) and a
unit `t ∈ A^×`, is the conjunction of the following fields.

- `mem_centralizerLattice`: every `ε i` lies in `𝔅`.
- `commute`: `t` commutes with every `ε i`.
- `mem_relativeOrderNormalizer`: `t` commutes with `β` and stabilizes the lattice chain
  (`t ∈ relativeOrderNormalizer S.chain S.b`).
- `val_mem_centralizerLattice`: `t ∈ 𝔅`.
- `cartan`: every `y ∈ B^×` (`centralizerUnitGroup S.b`) is `k₁ d k₂` with `k₁, k₂ ∈ U(𝔅)`
  (`relativeUnitFiltration S.chain S.b 0`) and `d = ∑ i, ε i t^{a i}`
  (`diagonalUnit hε commute a` of the module `IdempotentBlockFactorization`) for an antitone
  `a : Fin R → ℤ`.
- `matrixUnits`: there is a system of matrix units `e i j ∈ 𝔅` with diagonal `ε`
  (`IsMatrixUnits ε e`, module `MatrixUnitBlocks`), each commuting with `t`.
- `local_corner`: for every `k` and `x ∈ 𝔅`, either `ε k x ε k = t y` for some `y ∈ 𝔅`, or
  `ε k x ε k` is invertible in the corner ring: there is `y ∈ 𝔅` with
  `ε k x ε k y = ε k = y ε k x ε k`.
- `idem_ne_mul`: `ε k ≠ t y` for every `k` and every `y ∈ 𝔅`.
- `commute_centralizer`: `t` commutes with every element of `A` that commutes with `β`.
- `val_mem_centralizerLattice_one`: `t` lies in the radical `𝔓_𝔅 = 𝔅 ∩ 𝔓`
  (`centralizerLattice S.chain S.b 1`).
- `corner_pow`: there is `e > 0` prime to the residue characteristic `p` of `F` such that for
  every `k` and all `x, y ∈ 𝔅` with `ε k x ε k y = ε k`, one has
  `(ε k x ε k)^e = ε k + t z` for some `z ∈ 𝔅`.
- `residue_cases`: either there are units `c, c'` of `A` with `c, c⁻¹, c', c'⁻¹ ∈ 𝔅`, both
  commuting with every `ε i`, and `c + c' = 1`; or `p = 2` and for every `k` and `x ∈ 𝔅`, the
  element `ε k x ε k` lies in `t 𝔅` or in `ε k + t 𝔅`.

For the decomposition constructed in this module, `ε` consists of line projections, `t` is a
uniformizer of `E`, the corner rings `ε k 𝔅 ε k` are `𝔬_E ε k`, `e = q_E - 1` in `corner_pow`,
and the two cases of `residue_cases` are `q_E ≥ 3` and `q_E = 2`, where `q_E` is the order of
the residue field of `E`.

## Results

### Bases

- `lineProjection_apply`, `lineProjection_basis`, `basisMatrixUnit_apply`,
  `basisMatrixUnit_basis`, `basisMatrixUnit_self`: the defining formulas, the values on basis
  vectors, and `basisMatrixUnit w i i = lineProjection w i`.
- `isMatrixUnits_basisMatrixUnit w`: the matrix units of `w` form a system of matrix units with
  diagonal the line projections.
- `completeOrthogonalIdempotents_lineProjection w`: the line projections form a complete family
  of orthogonal idempotents of `End_E(V)`.
- `lineIdempotent_apply`, `completeOrthogonalIdempotents_lineIdempotent F w`,
  `isMatrixUnits_lineMatrixUnit F w`: the same statements in `End_F(V)`.
- `commute_subfieldEmbedding_restrictScalars`, `commute_subfieldEmbedding_lineIdempotent`,
  `commute_subfieldEmbedding_lineMatrixUnit`: `E`-linear endomorphisms, in particular the
  `ε i` and the matrix units, commute with the action of every `c ∈ E`
  (`subfieldEmbedding F E V c`).
- `lineIdempotent_mul_mul_lineIdempotent`: for an `F`-linear `x` commuting with the action of
  `E`, `ε k x ε k = c ε k` with `c = w_k^*(x w_k) ∈ E`.
- `elementAlgebra_map_smul_of_commute`: an endomorphism commuting with `β` commutes with the
  action of every element of `F[β]`.

### Lattice chains (namespace `LatticeChain`)

For a lattice chain `C` over a discrete valuation ring `O` and a basis `a` of `C.lattice 0`
over `O`, with `C.extendedBasis a` the basis of `V` extending it (module
`PeriodOneLatticeCoordinates`):

- `exists_extendedBasis_repr_eq C a hv i`: the coordinates of every `v ∈ C.lattice 0` in the
  extended basis lie in `O`;
- `basisMatrixUnit_mem_order C a hC i j`, `lineProjection_mem_order C a hC i`: if `C` has
  period one, the matrix units and line projections of the extended basis lie in `C.order`.

For a lattice chain `𝓛` over `𝔬_F`, a field `E` whose units stabilize `𝓛` (`hE`), the chain
`𝓛.subfieldChain E hE` of the same lattices over `𝔬_E` (module `SubfieldLatticeChain`) and an
`𝔬_E`-basis `a` of its zeroth lattice, with `w` the extended `E`-basis:

- `extendedBasis_mem_lattice_zero`: every `w_k` lies in `𝓛.lattice 0`;
- `exists_lineCorner_eq`: every `E`-linear `x ∈ 𝔄` (`𝓛.endFiltration 0`) satisfies
  `ε k x ε k = c ε k` for some `c ∈ 𝔬_E`;
- `lineIdempotent_ne_mul`: for a uniformizer `ϖ` of `𝔬_E` and `y ∈ 𝔄`, `ε k ≠ ϖ y`.

### Residue fields

For a finite extension `E` of the nonarchimedean local field `F` whose integers
`subfieldIntegers F E` form a discrete valuation ring, and a uniformizer `ϖ` of `𝔬_E`:

- `subfieldIntegers_exists_pow_eq_one_add_mul F E hϖ`: there is `e > 0` prime to the residue
  characteristic `p` of `F` such that `c^e ∈ 1 + ϖ 𝔬_E` for every unit `c` of `𝔬_E`;
- `subfieldIntegers_residue_cases F E hϖ`: either some `c ∈ 𝔬_E` has `c` and `1 - c` both
  units, or `p = 2` and every element of `𝔬_E` lies in `ϖ 𝔬_E` or in `1 + ϖ 𝔬_E`.

### Strata

- `Stratum.exists_isLineDecomposition S hS hper`: if `S` is a pure stratum and
  `S.chain.period = e(F[β] | F)` (`elementRamificationIndex F S.b`), there are `R`, a complete
  family `ε : Fin R → A` of orthogonal idempotents and a unit `t` with
  `IsLineDecomposition S hε t`.

## Proof

The statements about bases are computations on basis vectors. Orthogonality and idempotence of
the line projections and the multiplication rule of the matrix units follow from
`w_i^*(w_j) = δ_{ij}`, and completeness is `v = ∑ i, w_i^*(v) w_i` (`Module.Basis.sum_repr`).
They pass to `End_F(V)` through the ring homomorphism `endRestrictScalars F`.
`lineIdempotent_mul_mul_lineIdempotent` evaluates both sides at `v`, using `E`-linearity of `x`
on `ε k v = w_k^*(v) w_k`. `elementAlgebra_map_smul_of_commute`: the elements of `A` commuting
with `x` form a subalgebra containing `β`, so they contain the algebra `F[β]` generated by `β`
(`Algebra.adjoin_le`).

`exists_extendedBasis_repr_eq` compares two `O`-linear maps on `C.lattice 0`: the `i`-th
coordinate in the extended basis and the `i`-th coordinate in `a` followed by `O → K`. They
agree on the basis `a`. Then for a chain of period one, an endomorphism lies in `C.order`
exactly when it preserves `C.lattice 0` (`mem_order_iff_preserves_latticeZero`), and the
matrix unit `v ↦ w_j^*(v) w_i` maps `C.lattice 0` into `O w_i ⊆ C.lattice 0`.
`exists_lineCorner_eq` combines this with `lineIdempotent_mul_mul_lineIdempotent`: the
coordinate `w_k^*(x w_k)` is integral because `x w_k ∈ 𝓛.lattice 0`.
`lineIdempotent_ne_mul`: evaluating `ε k = ϖ y` at `w_k` and taking the `k`-th coordinate
gives `1 = ϖ c` with `c ∈ 𝔬_E`, contradicting that `ϖ` is not a unit.

`subfieldIntegers_exists_pow_eq_one_add_mul` takes `e = q_E - 1`. The residue field of `𝔬_E`
is finite (`IsLocalRing.ResidueField.finite_of_finite`) of characteristic `p`, so `q_E` is a
power of `p` and `q_E - 1` is prime to `p`, and `c^{q_E - 1} ≡ 1` modulo `ϖ` for every unit
`c` (`FiniteField.pow_card_sub_one_eq_one`). `subfieldIntegers_residue_cases`: if the residue
field has an element `r ∉ {0, 1}`, any lift `c` of `r` works. Otherwise every residue class is
`0` or `1`; then `2 = 0` in the residue field of `E`, hence in that of `F`, so `p = 2`.

`Stratum.exists_isLineDecomposition`: put `E = F[β]`, a field because the stratum is pure.
The chain `C = S.chain.subfieldChain E` has period one (`subfieldChain_period_eq_one` of the
module `MaximalCentralizerCartan`); choose an `𝔬_E`-basis `a` of `C.lattice 0`
(`exists_basis_latticeZero`) and a uniformizer `ϖ` of `𝔬_E`. Take `ε = lineIdempotent F w`
for the extended basis `w = C.extendedBasis a`, and `t` the action of `ϖ` on `V`
(`subfieldUnits F E V (subfieldIntegerUnit E hϖ.ne_zero)`). The fields are verified as follows.

- The `ε i` and the matrix units lie in `𝔄` by `lineProjection_mem_order` and
  `basisMatrixUnit_mem_order`, and they commute with `β` because they are `E`-linear. The
  action of every `c ∈ 𝔬_E` maps each lattice of the chain to itself, so it lies in `𝔅`, and
  `t` commutes with `β` and with every element of `B`; `t` normalizes the chain because `E^×`
  does. `t ∈ 𝔓_𝔅` is the Library theorem `GradedCentralizer.embedding_mem_endFiltration_one`
  (module `CentralizerResidueComparison`).
- `cartan` is `Stratum.exists_centralizer_cartan` of the module `MaximalCentralizerCartan`.
  The diagonal factor there acts on `w_i` by `ϖ^{λ i}`, which is
  `∑ i, ε i t^{λ i}` as computed on `v = ∑ i, w_i^*(v) w_i`.
- `local_corner`, `corner_pow` and `residue_cases` use the identification
  `ε k x ε k = c ε k`, `c ∈ 𝔬_E` (`exists_lineCorner_eq`), valid for every `x ∈ 𝔅`. If `c` is
  a unit, `c⁻¹ ε k` is the inverse in the corner ring; otherwise `c ∈ ϖ 𝔬_E`. If
  `ε k x ε k y = ε k` with `ε k y ε k = c' ε k`, evaluating at `w_k` gives `c c' = 1`, and
  then `(c ε k)^e = c^e ε k ∈ ε k + t 𝔅` by `subfieldIntegers_exists_pow_eq_one_add_mul`.
  For `residue_cases`, the units `c` and `1 - c` of `𝔬_E` from
  `subfieldIntegers_residue_cases` act on `V` as units `c, c'` of `A` with all required
  properties; in the other case the corner element `c ε k` lies in `ϖ 𝔬_E ε k` or in
  `ε k + ϖ 𝔬_E ε k`.
- `idem_ne_mul` is `lineIdempotent_ne_mul`.

## Relation to the literature

C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N) via compact open subgroups*
(1993), `bushnell-kutzko-1993-admissible-dual-gln`, in the proof of (5.2.7), printed
pp. 170–171 (PDF page = printed page + 12), choose for `𝔅` maximal a basis identifying `𝔅`
with `M(R, 𝔬_E)` and replace `y ∈ B^×` by an element of its `(U(𝔅), U(𝔅))`-double coset of
the form (5.2.8), `y = diag(ϖ^{a_1}, …, ϖ^{a_R})` with `a_1 ≥ ⋯ ≥ a_R` and `ϖ` a fixed prime
element of `E`.
The structure `IsLineDecomposition` isolates the consequences of this choice used later for
the groups `J`, `J¹`, `H¹` and their Iwahori decompositions with respect to the line
idempotents. The fields `corner_pow` and `residue_cases` encode the finiteness of the residue
field of `E` (`q_E - 1` prime to `p`, and the distinction `q_E ≥ 3` or `q_E = 2`). They have
no separate counterpart in BK93.
