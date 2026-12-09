# Volumes of the standard lattices of `M_m(D)` for the self-dual measure

Let `K` be a nonarchimedean local field, `D` a finite-dimensional central division algebra over
`K` of reduced degree `d`, with valuation lattices `𝔭_D^j = lattice K D j`, uniformizer `ϖ`
(`uniformizer K D`) and residue field `k_D` of order `Q`. Let `B` be a central simple
`K`-algebra with an isomorphism `e : B ≃ M_m(D)` (`m > 0`), and `ψ` a unitary additive character
of `K` with conductor exponent `c` (`additiveConductorExp ψ` of
`Langlands.HarmonicAnalysis.EulerPoincare.AdditiveConductor`). This module computes the volume of
the order `e⁻¹ M_m(𝒪_D)` for the self-dual Haar measure `μ` of the bicharacter
`(x, y) ↦ ψ(Trd(x y))` on `B`:

  `μ(e⁻¹ M_m(𝒪_D))² = Q^{m² (c d + 1 - d)}`.

It also proves the counting principle used to compute volumes of sets defined by conditions on
the reductions of matrices modulo `𝔭_D`. These volumes enter the value at `0` of Euler–Poincaré
functions on the Lie algebra of an inner form of `GL_n`, built from indicator functions of
parahoric orders.

## Statements

All declarations are in the namespace `Langlands.HarmonicAnalysis.EulerPoincare`.

### Self-dual measures and counting

- `measureReal_mul_measureReal_annihilator`: for a self-dual bicharacter `e` on a locally
  compact abelian group and a compact open subgroup `L`, the self-dual measure gives
  `μ(L) · μ(L^⊥) = 1`, where `L^⊥` is the annihilator of `L`.
- `measure_eq_ncard_mul_of_addFibres`: if `P` is measurable, `X` is covered by the fibres of `Φ`
  over a finite set `A`, and each fibre `X ∩ Φ⁻¹{a}` is a translate `g_a + P`, then
  `μ X = #A · μ P` for a translation-invariant measure `μ`.
- `measure_inter_preimage_eq_ncard_mul`: let `P ≤ H` be additive subgroups, `P` measurable, and
  `Φ` a map such that for `x, x' ∈ H`, `Φ x = Φ x'` exactly when `x - x' ∈ P`. Then for a finite
  set `S` of values taken by `Φ` on `H`, `μ(H ∩ Φ⁻¹ S) = #S · μ P`.

### Matrix lattices and reduction

- `matLattice K D m j`: the additive subgroup `M_m(𝔭_D^j)` of `M_m(D)`; `matLattice_antitone`.
- `resD K D y`: the residue in `k_D` of an integral `y ∈ D` (and `0` for non-integral `y`).
  `resD_eq_resD_iff`: two integral elements have the same residue exactly when their difference
  lies in `𝔭_D`; `exists_resD_eq`: every residue is the residue of an integral element.
- `matResidue K D m j X`: the matrix of residues of the entries of `ϖ^{-j} X`.
  `matResidue_eq_iff`: on `M_m(𝔭_D^j)`, two matrices have the same reduction exactly when their
  difference lies in `M_m(𝔭_D^{j+1})`; `exists_matResidue_eq`: the reduction of `M_m(𝔭_D^j)` is
  all of `M_m(k_D)`.
- `uniformizer_zpow_neg_mul_mem_lattice_iff`, `mul_mem_lattice_iff_of_ne_zero`: multiplication
  by `ϖ^{-j}`, or by any nonzero `x` of order `ordD x`, shifts the lattices `𝔭_D^j`.

### Lattices of `B`

- `algLattice K D e j`: the additive subgroup `e⁻¹ M_m(𝔭_D^j)` of `B`; `mem_algLattice`,
  `algLattice_antitone`.
- `algEquivHomeomorph K D e`: for the module topologies on `B` and `D` (and the product topology
  on matrices), `e` is a homeomorphism. Consequently `isOpen_algLattice`, `isCompact_algLattice`.
- `measure_algLattice_inter_preimage`: for a translation-invariant measure `μ` on `B` for which
  `e⁻¹ M_m(𝔭_D^{j+1})` is measurable, and a set `S ⊆ M_m(k_D)`, the elements of
  `e⁻¹ M_m(𝔭_D^j)` whose reduction lies in `S` form a set of measure
  `#S · μ(e⁻¹ M_m(𝔭_D^{j+1}))`.
- `measure_algLattice_eq_card_mul`: under the same hypotheses,
  `μ(e⁻¹ M_m(𝔭_D^j)) = Q^{m²} · μ(e⁻¹ M_m(𝔭_D^{j+1}))`.

### The self-dual volume

- `ordK_zpow`: `ord(a^k) = k · ord(a)` for `a ≠ 0` in `K` and `k ∈ ℤ`.
- `algebraMap_mem_lattice_zero`: elements of `𝒪_K` are integral in `D`.
- `isSelfDualBicharacter_reducedTrace`: `(x, y) ↦ ψ(Trd(x y))` is a self-dual bicharacter on
  `B` (from the library's `isSelfDualBicharacter_pairingCharacter`, the reduced-trace pairing
  being symmetric and nondegenerate).
- `mem_annihilator_algLattice_zero_iff`: the annihilator of `e⁻¹ M_m(𝒪_D)` for this bicharacter
  is `e⁻¹ M_m(𝔭_D^{c d + 1 - d})`.
- `measureReal_algLattice_zero_sq`: for the self-dual measure `μ`,
  `μ(e⁻¹ M_m(𝒪_D))² = Q^{m² (c d + 1 - d)}`.

## Proofs

`measureReal_mul_measureReal_annihilator`: the Fourier transform of the indicator of `L` is
`μ(L)` times the indicator of `L^⊥` (`bicharacterFourier_indicator`); transforming again gives
`μ(L) μ(L^⊥)` times the indicator of `L^⊥⊥`, which by Fourier inversion for the self-dual measure
is the indicator of `L` at `-x`. Evaluating at `0` gives `μ(L) μ(L^⊥) = 1`. The argument is the one
of the library's `bicharacterFourierConstant_eq_measureReal_mul`, with the inversion constant
equal to one.

`measure_eq_ncard_mul_of_addFibres` writes `X` as the finite disjoint union of its fibres and uses
translation invariance. In `measure_inter_preimage_eq_ncard_mul` the fibre of `H ∩ Φ⁻¹ S` over
`Φ(x₀)` (with `x₀ ∈ H`) is `x₀ + P` by the hypothesis on `Φ`.

`matResidue_eq_iff` reduces, entry by entry, to `resD_eq_resD_iff` for `ϖ^{-j} X_{ab}` and
`ϖ^{-j} X'_{ab}`, which are integral, and to the shift `ϖ^{-j} 𝔭_D^{j+1} = 𝔭_D`. For
`exists_matResidue_eq`, lift each residue to an integral `y_{ab}` and take `X = (ϖ^j y_{ab})`.

`algEquivHomeomorph`: `e` and `e⁻¹` are `K`-linear maps between finite-dimensional spaces with
their module topologies (the product topology on `M_m(D) = Fin m → Fin m → D` is the module
topology), hence continuous. `M_m(𝔭_D^j)` is compact and open (`isCompact_setOf_entries`,
`isOpen_setOf_entries` of `Langlands.Algebra.DivisionParahoric`), so its preimage is too.
`measure_algLattice_inter_preimage` applies `measure_inter_preimage_eq_ncard_mul` with
`H = e⁻¹ M_m(𝔭_D^j)`, `P = e⁻¹ M_m(𝔭_D^{j+1})` and `Φ = matResidue j ∘ e`; taking
`S = M_m(k_D)`, of cardinality `Q^{m²}`, gives `measure_algLattice_eq_card_mul`.

`mem_annihilator_algLattice_zero_iff`: let `u = ϖ_K^{-c}` with `ϖ_K = baseUniformizer K D` of
order one, so `u` has order `-c` and `u` has order `-c d` in `D` (`ordD_algebraMap`). Since
`e⁻¹ M_m(𝒪_D)` is stable under multiplication by `𝒪_K`, the condition `ψ(Trd(x z)) = 1` for all
`x ∈ e⁻¹ M_m(𝒪_D)` is equivalent to: `ψ(Trd(x z) 𝒪_K) = 1` for all such `x`, i.e. (by the
definition of the conductor exponent) `Trd(x z) ∈ 𝔭_K^c`, i.e. `Trd(x · u z) ∈ 𝒪_K`. By
`forall_valuation_reducedTrace_mul_le_one_iff_matrix` of
`Langlands.Algebra.DivisionMatrixReducedTrace` (the dual of `M_m(𝒪_D)` under the reduced trace
is `M_m(𝔭_D^{1-d})`) this says that the entries of `e(u z)` lie in `𝔭_D^{1-d}`, i.e. that the
entries of `e(z)` lie in `𝔭_D^{c d + 1 - d}`.

`measureReal_algLattice_zero_sq`: from `measure_algLattice_eq_card_mul`, by induction on
`j ∈ ℤ`, `μ(e⁻¹ M_m(𝔭_D^j)) = Q^{-m² j} μ(e⁻¹ M_m(𝒪_D))`. With `k = c d + 1 - d`,
`measureReal_mul_measureReal_annihilator` and `mem_annihilator_algLattice_zero_iff` give
`μ(e⁻¹ M_m(𝒪_D)) · Q^{-m² k} μ(e⁻¹ M_m(𝒪_D)) = 1`.
