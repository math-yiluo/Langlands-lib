# The spin representation of `𝔨` on a Clifford module

Module: `Langlands.Representation.RealReductive.SpinRepresentation`, namespace
`Langlands.RealReductive.DiracSpin`.

In the setting of `Langlands.RealReductive.Dirac.DiracInequalityStatement` (orthonormal frames
`x` of `𝔭` and `y` of `𝔨` for an invariant symmetric form `B`, `IsCartanFrame`, and a Clifford
family `γ`), this module proves that the spin action
`σ(Y) = spinMatrix B x γ Y = -¼ ∑_{a,b} B([Y, x_a], x_b) γ_b γ_a` is a representation of
`𝔨 = span y` (Borel–Wallach 2000, II.6.3, printed p. 42).

## Proof

* `cliff B x γ U = ∑_a B(U, x_a) γ_a` is the Clifford action of `U ∈ 𝔭`.
* `cartan_antisymm`: `B([Y, U], V) = -B(U, [Y, V])` (invariance and symmetry).
* `spinMatrix_comm`: `[σ(Y), γ_c] = c([Y, x_c])` for every `Y`. The commutator
  `[γ_b γ_a, γ_c]` is computed with `clifford_comm_mul`
  (`γ_b γ_a γ_c - γ_c γ_b γ_a = 2δ_ac γ_b - 2δ_bc γ_a`), and the antisymmetry of
  `(a, b) ↦ B([Y, x_a], x_b)` collects the two terms.
* `coeff_identity`: for `Y' ∈ 𝔨`, the coefficients satisfy
  `B([[Y, Y'], x_D], x_F) = ∑_E B([Y', x_D], x_E) B([Y, x_E], x_F) + ∑_E B([Y', x_E], x_F) B([Y, x_E], x_D)`,
  from the Jacobi identity and the expansion `expand_lie` of `[Y, U]` along the frame for
  `U ∈ 𝔭` (`lie_mem_span_x`: `ad 𝔨` preserves `𝔭`).
* `spinMatrix_lie`: `σ([Y, Y']) = σ(Y) σ(Y') - σ(Y') σ(Y)` for `Y' ∈ 𝔨`. The commutator of
  `σ(Y)` with `γ_e γ_d` follows from `spinMatrix_comm` by the derivation rule, and
  `coeff_identity` matches coefficients.
