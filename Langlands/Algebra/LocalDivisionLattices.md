# Valuation lattices of a local central division algebra

Module `Langlands.Algebra.LocalDivisionLattices`, namespace `Langlands.CentralDivision`.

Let `K` be a nonarchimedean local field (`IsNonarchimedeanLocalField K`, with its valuative
relation and topology) and `D` a finite-dimensional central division algebra over `K`. The module
works with the reduced-norm valuation `v = localReducedNormIntValuation K D` (module
`Langlands.Algebra.LocalDivisionValuation`), with values in `ℤᵐ⁰`, and builds from it the
filtration of `D` by the ideals `𝔓_D^j` of the maximal order. Nothing beyond the ultrametric
property of `v`, its multiplicativity and the relation `v(x)^n = v_K(N_{D/K}(x))` with the reduced
degree `n` is used; the structure theory of `D` (ramification index, uniformizers of `D`) is not.

## Definitions

* `ordD K D x = -log (v x)`: the integer order of `x` (equal to `0` at `x = 0` by the convention
  `log 0 = 0`). For `x ≠ 0`, `v x = exp (-ordD x)` (`localReducedNormIntValuation_eq_exp`).
* `lattice K D j`, for `j : ℤ`: the additive subgroup `{x | v x ≤ exp (-j)}` of the elements of
  order at least `j`, together with `0`. (By the classical theory of local division algebras, in
  which the reduced norm of a uniformizer of `D` is a uniformizer of `K`, this is the `j`-th power
  of the maximal ideal `𝔓_D` of the maximal order; the module neither uses nor proves this.)
* `shell K D j = lattice K D j \ lattice K D (j + 1)`: the nonzero elements of order exactly `j`
  (`mem_shell`: `x ∈ shell K D j ↔ x ≠ 0 ∧ ordD K D x = j`).
* `unitLattice K D ℓ`, for `ℓ : ℕ`: the subgroup of `Dˣ` of the units `u` with
  `u - 1 ∈ lattice K D (ℓ + 1)`, a principal congruence subgroup. Closure under
  inverses uses `v u = 1` for such `u` (`valuation_eq_one_of_sub_one_mem`, from the strict
  ultrametric inequality) and `u⁻¹ - 1 = -u⁻¹ (u - 1)`.

## Algebraic properties

* `ordD_mul`, `ordD_one`, `ordD_inv`: the order is additive on nonzero elements.
* `lattice_antitone`, `mul_mem_lattice` (`lattice K D i · lattice K D j ⊆ lattice K D (i + j)`),
  `mem_lattice_ordD`,
  `not_mem_lattice_ordD_add_one`, `one_mem_lattice_zero`, `pow_mem_lattice`.
* `valuation_add_of_mem`, `add_ne_zero_of_mem`, `ordD_add_of_mem`: adding an element `t` of
  `lattice K D (ordD x + 1)` to `x ≠ 0` gives a nonzero element with the valuation and order of `x`.
* `localReducedNormIntValuation_pow`: `v(x)^n` is the image in `ℤᵐ⁰` of the valuation of the regular
  norm `Algebra.norm K x`, from `valuation_regularNorm_eq_localReducedNormValuation_pow`.
* `mem_unitLattice`, `unitLattice_antitone`, `ordD_unit_of_mem_unitLattice` (the elements of
  `unitLattice K D ℓ` have order `0`).

## Topological properties

From here `D` carries the module topology over `K` (`IsModuleTopology K D`).

* `continuous_algebraNorm`: `x ↦ Algebra.norm K x` is continuous, as the determinant of the left
  multiplication matrix in a basis, whose entries are `K`-linear in `x`.
* `lattice_mem_nhds`, `isOpen_lattice`, `isClosed_lattice`: every lattice is a neighbourhood of `0`,
  since by the relation above it contains the preimage under the regular norm of a valuation ball
  of `K`; an additive subgroup that is a neighbourhood of `0` is open and closed.
* `isCompact_lattice_zero`: `lattice K D 0` is the carrier of the finitely generated
  `𝒪[K]`-module `localDivisionIntegerLattice K D` (`localDivisionIntegerLattice_finite`), hence
  the image of `𝒪[K]^m` under a continuous map; `isCompact_lattice` follows for every index by
  multiplying by a power of a nonzero element of `lattice K D 1`
  (`exists_ne_zero_mem_lattice_one`, the image of a scalar of valuation less than one).
* `iInter_lattice`, `exists_lattice_subset`: the lattices of nonnegative index meet in `0`, so by
  compactness every neighbourhood of `0` contains one of them. `exists_lattice_superset`: every
  compact set lies in some `lattice K D (-j)`.
* `isOpen_shell`, `isOpen_unitLattice`.
* `exists_unitLattice_subset`: the subgroups `unitLattice K D ℓ` form a basis of neighbourhoods of
  `1` in `Dˣ` with its topology induced by `u ↦ (u, u⁻¹)`; this uses that `u⁻¹` lies in the same
  congruence subgroup as `u`.

## Sources

The filtration of a local division algebra by the powers of its maximal ideal and the principal
congruence subgroups `1 + 𝔓_D^m` are those of Deligne–Kazhdan–Vignéras, *Représentations des
algèbres centrales simples p-adiques* (in Bernstein–Deligne–Kazhdan–Vignéras, *Représentations
des groupes réductifs sur un corps local*, Hermann, 1984), B.1.d, printed pp. 79–80, retained
source `bdkv-1984-representations-local-field`. The module derives them from the reduced-norm
valuation; the proofs are internal.
