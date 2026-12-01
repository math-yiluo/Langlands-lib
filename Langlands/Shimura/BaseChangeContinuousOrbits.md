# Continuous orbits after extension of scalars from an adic lattice

This module gives a criterion for the Galois action on `L ⊗[O] V` to have
continuous orbits, where `V` is a Galois action on a finite module over a
commutative ring `O` and `L` is a topological field with an `O`-algebra
structure. Continuity is meant as in `HasContinuousOrbits` (module
[ContinuousOrbitGaloisAction](ContinuousOrbitGaloisAction.md)): every orbit
map `g ↦ g · x` of `Gal(K̄/K) = Field.absoluteGaloisGroup K` is continuous for the module topology of
`L ⊗[O] V` over `L`. The action on `L ⊗[O] V` is
`LatticeGaloisRepresentation.baseChangeAction` (module
[LatticeGaloisRepresentation](LatticeGaloisRepresentation.md)). The intended
case is `O` the ring of integers of an `ℓ`-adic coefficient field, or a
product of such rings, `L` a completion and `ℓ` the residue characteristic.
`V` need not be free over `O` and may have torsion.

## Results

Both results are in the namespace `Langlands.Shimura.LatticeGaloisRepresentation`.
They use the hypothesis

`hsmall`: the map `(r, c) ↦ algebraMap O L (ℓ^r * c)` tends to `0` along
`atTop ×ˢ ⊤` on `ℕ × O`.

This says that the image of `ℓ^r O` in `L` lies in any given neighbourhood
of zero once `r` is large enough.

- `tendsto_one_tmul_pow_smul`: for a finite `O`-module `M` and under
  `hsmall`, the vectors `1 ⊗ ℓ^r m` of `L ⊗[O] M` tend to `0` along
  `atTop ×ˢ ⊤` on `ℕ × M`, for the module topology over `L`. Proof: choose
  a surjection `f : O^n → M` (`Module.Finite.exists_fin'`). The filter
  `atTop ×ˢ ⊤` on `ℕ × M` is the image of `atTop ×ˢ ⊤` on `ℕ × O^n`. For
  `c ∈ O^n`, `1 ⊗ ℓ^r f(c) = ∑_i algebraMap O L (ℓ^r c_i) • e_i`, where
  `e_i = 1 ⊗ f(δ_i)` for the standard basis vectors `δ_i`. Each summand
  tends to `0` by `hsmall` and continuity of scalar multiplication, and so
  does the finite sum, because addition is continuous in the module topology.
- `hasContinuousOrbits_baseChangeAction`: let `V` be a Galois action on a
  finite `O`-module, assume `hsmall`, and assume
  `hloc`: for every `m ∈ V` and every `r` there is an open subgroup `H` of
  `Gal(K̄/K)` with `h · m - m ∈ ℓ^r V` for all `h ∈ H`.
  Then `HasContinuousOrbits (baseChangeAction V)`. Proof: first the orbit of
  `1 ⊗ m` is continuous at each `g₀`. Given a neighbourhood `N` of `0`,
  `tendsto_one_tmul_pow_smul` gives `r` with `1 ⊗ ℓ^r m' ∈ N` for all `m'`.
  `hloc` gives `H` for `m` and `r`. For `g ∈ g₀ H`,
  `g · m - g₀ · m = g₀ · (g₀⁻¹g · m - m) = ℓ^r (g₀ · m')`. So
  `1 ⊗ (g · m) - 1 ⊗ (g₀ · m) ∈ N`, and `g₀ H` is a neighbourhood of `g₀`.
  For `a ⊗ m` the orbit is `a` times the orbit of `1 ⊗ m`. A general tensor
  is a finite sum of pure tensors, and its orbit map is the sum of their
  orbit maps.

## Mathematical origin

This is the standard argument that a Galois representation defined through
a lattice is continuous when its action on each reduction modulo `ℓ^r` is
smooth. The `ℓ`-adic cohomology of J. S. Milne, *Étale Cohomology* (1980),
Chapter V, §1, has this shape: `ℚ_ℓ ⊗ lim_r H^q(X, ℤ/ℓ^r)`. Harris–Taylor,
*The Geometry and Cohomology of Some Simple Shimura Varieties* (2001), III.2,
p. 96, state the continuity of the Galois action on the `λ`-adic cohomology
of their Shimura varieties, which has the same shape. This module proves the
criterion for an arbitrary finite `O`-module and replaces the `ℓ`-adic
topology on `L` by the hypothesis `hsmall`.
