# The minimal modulus of `GL_N` at diagonal points

Lean module: `Langlands.BaseChange.GeneralLinearActualModulus`, namespace
`Langlands.BaseChange` (the `GL_N` results in `Langlands.BaseChange.GeneralLinearActual`). The
module computes the Library's minimal modulus `HarishChandraSchwartz.rationalMinimalModulus` of
the actual group `G F N` of `Langlands.BaseChange.GeneralLinearActualPoints`, for the diagonal
torus and a strictly decreasing cocharacter, as the block modulus of the finest block shape of
the matrix group. At the diagonal matrix of units `a_1, …, a_N` its value is
`∏_{i<j} |a_i| / |a_j|`, the modulus `δ₀` of the upper triangular Borel subgroup.

## Haar characters under topological group isomorphisms

`H`, `K` are locally compact topological groups with Borel σ-algebras.

- `mulEquivHaarChar_conj`: for `ψ : H ≃ₜ* K` and `φ : H ≃ₜ* H`,
  `mulEquivHaarChar (ψ⁻¹ φ ψ) = mulEquivHaarChar φ`, where `ψ⁻¹ φ ψ` is the automorphism
  `ψ.symm.trans (φ.trans ψ)` of `K`. The Haar measure of `K` pulled back along `ψ` is a regular
  Haar measure `ν` on `H`, and Mathlib's `mulEquivHaarChar_smul_preimage` for both automorphisms,
  applied to the image of a compact neighbourhood `C` of `1`, gives
  `mulEquivHaarChar (ψ⁻¹ φ ψ) · ν(C) = ν(φ C) = mulEquivHaarChar φ · ν(C)` with
  `0 < ν(C) < ∞`.
- `subgroupEquivOfMem`: the restriction of `e : G₁ ≃ₜ* G₂` to subgroups `U₁`, `U₂` with
  `x ∈ U₁ ↔ e x ∈ U₂`, as a topological group isomorphism `U₁ ≃ₜ* U₂`; with
  `subgroupEquivOfMem_apply` and `subgroupEquivOfMem_symm_apply`.
- `normalizerCharacter_transport`: under the same hypotheses, and for locally compact `U₁`,
  `U₂`, the Haar character `HaarModulus.normalizerCharacter U₁ g` of conjugation by an element
  `g` of the normalizer of `U₁` equals `HaarModulus.normalizerCharacter U₂ (e g)`. Conjugation by
  `e g` on `U₂` is the transport of conjugation by `g` on `U₁` along `subgroupEquivOfMem`, and
  `mulEquivHaarChar_conj` applies.

## The finest block shape

- `finestShape N : GeneralLinear.BlockShape N` has `N` blocks of size `1`; its parabolic
  subgroup is the upper triangular Borel subgroup, its Levi subgroup the diagonal torus.
  `uncuts_finestShape`: it has no uncut positions, so `blockSimpleRoots_finestShape`: the set
  `GroupScheme.GeneralLinear.blockSimpleRoots F (finestShape N)` is empty.
- `normalizedAbs_ofInstances`: the normalized absolute value of
  `LocalFieldData.ofInstances F` is `LocalField.residueNormalizedAbsoluteValue F`.
- `finestShape_index`: the block index map of the finest shape is the identity of `Fin N`.
- `diagonalUnits_mem_finestShape_parabolic`: a diagonal matrix of units lies in the parabolic
  subgroup of the finest shape (`BlockShape.mem_parabolic_iff`: it vanishes below the diagonal).
- `leviModulus_finestShape_diagonal`: the block modulus
  `(LocalFieldData.ofInstances F).leviModulus (finestShape N)` of the Levi projection of
  `diag(a)` equals `∏_i ∏_{j>i} |a_i| / |a_j|`. `LocalFieldData.leviModulus_apply` writes the
  block modulus as `∏_{i<j} |det m_i|^{n_j} / |det m_j|^{n_i}` over the blocks `m_i` of sizes
  `n_i`; for the finest shape all sizes are `1` and the `1 × 1` block `m_i` is `a_i`.

## Comparison with the actual group

`ν` is a cocharacter of the diagonal torus whose coordinates
`GroupScheme.GeneralLinear.cocharacterCoordEquiv (Fin N) F ν` are strictly decreasing, and
`iD` is the diagonal torus `GroupScheme.GeneralLinear.diagonalTorus (Fin N) (CommRingCat.of F)`.

- `mem_standardUnipotentPoints_iff`, `mem_standardParabolicPoints_iff`: the standard unipotent
  and parabolic points `standardUnipotentPoints iD ν ∅` and `standardParabolicPoints iD ν ∅` of
  the minimal parabolic are the preimages under `e F N` of the unipotent subgroup and of the
  parabolic subgroup of `finestShape N`. These are the published
  `GroupScheme.GeneralLinear.standardUnipotent_blockSimpleRoots` and
  `standardParabolic_blockSimpleRoots` for the empty set of simple roots, rewritten with
  `blockSimpleRoots_finestShape` and `blockShapeUnipotentPoints_eq_comap`,
  `blockShapeParabolicPoints_eq_comap`.
- `rationalMinimalModulus_eq_leviModulus`: for `p` in the minimal parabolic points,
  `rationalMinimalModulus iD ν p` equals the block modulus of the finest shape at the Levi
  projection of `e F N p`. The minimal modulus is the Haar character of conjugation by `p` on
  the unipotent radical; by `normalizerCharacter_transport` along `e F N` it is the Haar
  character of conjugation by `e F N p` on the matrix unipotent subgroup, which the published
  `Parabolic.localFieldGeneralLinearModulusCompatibility` identifies with the block modulus
  composed with the Levi projection.

## Source

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques, d'après Harish-Chandra*,
J. Inst. Math. Jussieu 2 (2003), I.1, printed p. 240, literature ID `waldspurger-2003-plancherel`:
`δ_P` is the modulus of a parabolic subgroup `P = MU`, which appears in the integration formula
`∫_G f = ∫_{U × M × K} f(umk) δ_P(m)⁻¹`. The value `∏_{i<j} |a_i| / |a_j|` for the Borel subgroup
of upper triangular matrices of `GL_N` is the standard computation of this modulus; the module
proves it from the Library's block modulus of `GL_N` rather than citing it.
