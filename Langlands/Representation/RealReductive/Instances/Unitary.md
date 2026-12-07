# The unitary groups `U(p, q)` as linear real reductive groups

Module `Langlands.Representation.RealReductive.Instances.Unitary`, namespace
`Langlands.RealReductive`. The module realizes the unitary groups `U(p, q)` as instances of
the structure `RealReductiveGroup 𝔸 G` of `Langlands.Representation.RealReductive.Basic`,
in the real algebra `𝔸 = Unit → M_n(ℂ)` with the placewise conjugate transpose as positive
involution, on the Library's unitary subgroups `σ.unitary` with their subgroup topology.
It gives the two specializations used at the real places of the Clozel unitary groups:
`U(n - 1, 1)` on `(ClozelRealPlace.noncompactInvolution n).unitary`, whose fixed subgroup
of the Cartan involution is the Library's `harrisUnitaryK n Unit ()`, and `U(n)` on
`(ClozelRealPlace.compactInvolution n).unitary`, whose fixed subgroup is the whole group.

## Source

Wallach, *Real Reductive Groups I* (1988), Example 2.1.2, printed pp. 42–43. Example (5)
defines `O(p, q)`, `p + q = n`, by the equations `g I_{p,q} g* = I_{p,q}` with `I_{p,q}`
equal to `I` on `ℝ^p` and `-I` on `ℝ^q`. Example (7) identifies `ℂ^{p+q} = ℂ^p ⊕ ℂ^q`
with a real vector space of twice the dimension and sets
`U(p, q) = GL(n, ℂ) ∩ O(2p, 2q)`, `n = p + q`, a real reductive group; `U(n) = U(n, 0)`.
Wallach §2.1.5, printed p. 44, defines `K₀ = {g ∈ G₀ | θ(g) = g}` for the Cartan
involution `θ(g) = (g⁻¹)*` and notes `K₀ = G₀ ∩ O(n)`.

Comparison. Under `ℂⁿ ≅ ℝ²ⁿ`, `M_n(ℂ)` is a real subalgebra of `M_{2n}(ℝ)`, the
conjugate transpose of a complex matrix is the transpose of its real form, and
`J = diag(1_p, -1_q)` becomes `I_{2p,2q}` (after ordering the real coordinates). So for
`g ∈ GL(n, ℂ)` the condition `g ∈ O(2p, 2q)` reads `g J g* = J`, equivalently
`g J g* J = 1` as `J² = 1`. This module works directly in the real algebra `M_n(ℂ)` (as the
single factor of `Unit → M_n(ℂ)`) with the conjugate transpose, which is how the structure
of `Basic` replaces `M_n(ℝ)` with the transpose by a finite-dimensional real algebra with a
positive involution. The fixed subgroup of the Cartan involution consists of the unitary
matrices in the group, Wallach's `G₀ ∩ O(2n)`; for `p ≤ n` these are the elements commuting
with `J`, that is, block diagonal with blocks in `U(p)` and `U(q)`. The module proves the
description by commutation with `J` and does not prove the block decomposition
`U(p) × U(q)`.

## Declarations

### Ambient algebra

- `isModuleTopology_piMatrixComplex n I` (instance): for finite `I`, the product topology
  on `I → Matrix (Fin n) (Fin n) ℂ` is its real module topology
  (`isModuleTopologyOfFiniteDimensional`: a finite-dimensional Hausdorff real vector
  space carries the module topology). `RealReductiveGroup 𝔸 G` takes this as an instance
  argument; the pinned Mathlib does not find it by instance search, since `IsModuleTopology ℝ ℂ`
  is not a global instance.

### The unitary group of an involution `X ↦ J X* J`

Fix `n`, an involution `σ : AlgebraInvolution ℝ (Unit → M_n(ℂ))` and a matrix `J` with
`hJ : star J = J` and `hσ : ∀ X, σ X () = J * star (X ()) * J`, i.e. `σ` acts as
`X ↦ J X* J` on the single factor. Then `J * J = 1` (`signatureForm_mul_self`, from
`σ 1 = 1`).

- `signatureEquations n J : Set ((Unit → M_n(ℂ)) → ℝ)`: the functions
  `X ↦ ℓ(X J X* J - 1)` for `ℓ : Module.Dual ℝ (Unit → M_n(ℂ))`, with `J` placed in the
  single factor (`fun _ => J`).
- `signatureEquations_subset_polynomialFunctions`: each is a real polynomial function, the
  diagonal of the real bilinear form `(X, Y) ↦ ℓ(X J Y* J)` plus the constant `-ℓ(1)`
  (`bilin_diag_mem_polynomialFunctions`, `const_mem_polynomialFunctions`).
- `signatureForm_eq` (`σ X = J X* J` in `Unit → M_n(ℂ)`), `signatureForm_star`
  (`σ(X*) = (σ X)*`, using `J* = J`), `signatureForm_mem_unitary_iff`
  (`u ∈ σ.unitary ↔ u J u* J = 1`), `signatureForm_mem_unitary_iff_equations` (the common
  zero set on units of `signatureEquations n J` is `σ.unitary`, since a vector on which all
  real linear functionals vanish is zero, `Module.forall_dual_apply_eq_zero_iff`),
  `signatureForm_dagger_mem_unitary` (`σ.unitary` is stable under `u ↦ u*`: from
  `σ u = u⁻¹` one gets `u* σ(u*) = (σ u · u)* = 1`).
- `signatureFormGroup n σ J hJ hσ : RealReductiveGroup (Unit → M_n(ℂ)) σ.unitary`:
  - `dagger = piConjTranspose n Unit`, positive by `piConjTranspose_isPositive`;
  - `toUnits = σ.unitary.subtype`, an embedding for the subgroup topology
    (`Topology.IsEmbedding.subtypeVal`);
  - `equations = signatureEquations n J`;
  - `hull = σ.unitary`, so `range_le` and `isOpen_range` hold because the image of
    `toUnits` is the whole hull, and `dagger_mem_hull`, `dagger_mem_range` follow from
    `signatureForm_dagger_mem_unitary`.
- `signatureFormGroup_dagger`, `signatureFormGroup_toUnits`, `signatureFormGroup_equations`,
  `signatureFormGroup_hull` (simp lemmas, all `rfl`).
- `signatureFormGroup_cartan_val`: the Cartan involution `θ(g) = (g*)⁻¹` is `g ↦ J g J`
  (as elements of `Unit → M_n(ℂ)`): `g⁻¹ = σ g = J g* J`, so `(g⁻¹)* = J g J`.
- `signatureFormGroup_mem_maximalCompact_iff`: `g ∈ maximalCompact` iff the component
  `x = g ()` satisfies `x J = J x`. Proof: `g ∈ K` iff `x* x = 1`
  (`RealReductiveGroup.mem_maximalCompact_iff_dagger_mul_self`). From `x J x* J = 1` and
  `J² = 1`, `x J x* = J`; if `x* x = 1` then `x J = (x J x*) x = J x`; if `x J = J x` then
  `x x* = J (J x x* J) J = J (x J x* J) J = 1`, hence `x* x = 1` (`mul_eq_one_comm` for
  square matrices).

### `U(p, q)`

- `unitaryGroup n p : RealReductiveGroup (Unit → Matrix (Fin n) (Fin n) ℂ)
  (AlgebraInvolution.pi fun _ : Unit => signatureAdjoint n p).unitary` is
  `signatureFormGroup` with `J = signatureMatrix n p` (`signatureMatrix_star`); the
  hypothesis `hσ` holds by `rfl`, since `signatureAdjoint n p X = J⁻¹ X* J` and the inverse
  of `signatureUnit n p` is `signatureMatrix n p` itself. For `p ≤ n`, `J = diag(1_p, -1_q)`,
  `q = n - p`, and the group is `U(p, q)`; for `n ≤ p`, `J = 1` and the group is `U(n)`.
- `unitaryGroup_dagger`, `unitaryGroup_toUnits`, `unitaryGroup_equations`,
  `unitaryGroup_hull` (`rfl`): `†` is `piConjTranspose n Unit`, `toUnits` the inclusion, the
  equations `ℓ(X J X* J - 1) = 0`, the hull the whole group.
- `unitaryGroup_cartan_val`: `θ(g) = J g J`.
- `unitaryGroup_mem_maximalCompact_iff`: `K` consists of the elements whose component
  commutes with `signatureMatrix n p`.
- `unitaryGroup_maximalCompact_eq_top`: for `n ≤ p`, `K` is the whole group (then
  `signatureMatrix n p = 1`).

### The real places of the Clozel unitary groups

- `clozelNoncompactUnitary n : RealReductiveGroup (Unit → Matrix (Fin n) (Fin n) ℂ)
  (ClozelRealPlace.noncompactInvolution n).unitary` is `signatureFormGroup` with
  `J = signatureMatrix n (n - 1)`. `noncompactInvolution n` is
  `harrisArchimedeanInvolution n Unit ()`, that is
  `AlgebraInvolution.pi fun i => signatureAdjoint n (if i = () then n - 1 else n)`, and the
  hypothesis `hσ` holds by `rfl` once the `if` is evaluated at `()`. For `n ≥ 1` the group is
  `U(n - 1, 1)`.
- `clozelNoncompactUnitary_dagger`, `clozelNoncompactUnitary_toUnits`,
  `clozelNoncompactUnitary_equations`, `clozelNoncompactUnitary_hull` (`rfl`), and
  `clozelNoncompactUnitary_cartan_val` (`θ(g) = J g J`).
- `clozelNoncompactUnitary_maximalCompact`:
  `(clozelNoncompactUnitary n).maximalCompact = harrisUnitaryK n Unit ()`. The subgroup
  `harrisUnitaryK n Unit ()` (module `Langlands.Shimura.Unitary.HarrisUnitaryArchimedeanPair`)
  consists of the elements whose component commutes with `signatureMatrix n (n - 1)`, which
  is the description of `K` by `signatureFormGroup_mem_maximalCompact_iff`; for `n ≥ 1` it
  is `U(n - 1) × U(1)`.
- `clozelCompactUnitary n` (an `abbrev` for `unitaryGroup n n`):
  `RealReductiveGroup (Unit → Matrix (Fin n) (Fin n) ℂ)
  (ClozelRealPlace.compactInvolution n).unitary`. `compactInvolution n` is
  `AlgebraInvolution.pi fun _ : Unit => signatureAdjoint n n`, the involution of
  `unitaryGroup n n`, so the group of `unitaryGroup n n` is the carrier
  `(ClozelRealPlace.compactInvolution n).unitary` of `U(n)`.
- `clozelCompactUnitary_maximalCompact`: its fixed subgroup `K` is the whole group
  (`unitaryGroup_maximalCompact_eq_top`). The module does not prove that the group is
  compact.

## Scope

The module constructs the instances and identifies their Cartan involutions and fixed
subgroups by matrix equations. It does not prove compactness or maximality of `K`, the
block decomposition `K = U(p) × U(q)`, connectedness, or any statement about the Lie
algebra.

## Sources

- N. R. Wallach, *Real Reductive Groups I*, Academic Press, 1988, retained as
  `wallach-1988-real-reductive-groups-i`, SHA-256
  `c021af2481d3ab479ab1cca0ae66e3e077fcfdec11b77df02b4b91cd31ba8dc9` (PDF page = printed
  page + 20): §2.1.1, printed p. 42; Example 2.1.2 (5) and (7), printed p. 43; §2.1.5,
  printed p. 44.

The choice of these instances is described in §1.4 and work package WP3 (D3.2) of the note
`notes/representation/real-reductive-groups-design.md`.
