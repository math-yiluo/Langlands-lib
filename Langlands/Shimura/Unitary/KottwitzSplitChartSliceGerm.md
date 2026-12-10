# The germ value of matched slice orbital integrals on one factor of a split chart

Let `C` be continuous cyclic coordinates on the factor `R = K_w ⊗[ℚ_p] L` of a split chart, with
field factor `L'`, let `y ∈ GL_n(K_w)` have commutant `O[y]` and let `z ∈ GL_n(R)` have fixed
algebra `S[z]` at its ordered product `ẑ`.

## Main declarations

- `fieldFixedAlgebra_isTopologicalRing₂`, `commutant_isTopologicalRing₂`: the subspace topologies
  make `S[z]` and `O[y]` topological rings.
- `germ_value_of_sliceOrbitalMatching` (**the germ value of matched slice orbital integrals**):
  let `e_A : O[y] ≅ ∏ A_i` and `e_B : S[z] ≅ ∏ B_i` be continuous ring isomorphisms onto products
  of central simple algebras over local fields `K_i` (with `A_i ≅ M_{n_i}(K_i)`,
  `B_i ≅ M_{m_i}(D_i)` of reduced degree `n_i`) with common subfields `T_i` of degree `n_i`
  (embedded by `ι_A`, `ι_B`), carrying Haar measures `μA`, `μB` to the products of the
  reduced-trace unit Haar measures. Let `κ ∈ ∏ T_i` give `y` in `O[y]` and the cyclic norm of `ẑ`
  in `S[z]`, and let `g` conjugate the embedding of `∏ T_i` into `M_n(L')` through `S[z]` to the one
  through `O[y]`. Suppose that `b_A`, `b_B` have equal orbital integrals at slice points near the
  identity in the sense of the conclusion of `exists_sliceOrbitalMatching`, that `u_A y` is regular
  semisimple at the power-shifted slice points of regular torus elements near zero, and that the
  orbital integrals on the `A` side converge there. Then, assuming the product elliptic germ
  identity and the power shift test transfer, `b_A(0) = ∏ (-1)^{n_i - m_i} b_B(0)`.

## Proofs

The theorem is `germ_value_of_sliceMatching` (module `PowerShiftGermTransfer`) with
`d = C.degree`, the length of the cyclic norm on the field factor `L'`. For a regular
`a ∈ ∏ T_i` near zero, the slice points are `u_B` with `u_B - 1 = e_B⁻¹(ι_B(a))` and `u_A` with
`u_A - 1 = e_A⁻¹(ι_A((1 + a)^d - 1))`. As an element of the fixed algebra, `u_B` lies in the
`τ`-centralizer of `ẑ`, so the cyclic norm of `u_B ẑ` is `u_B^d` times the cyclic norm of `ẑ`
(`cyclicNorm_mul_left_of_sigmaCentralizer`), the image of `(1 + a)^d κ` in `S[z]`; conjugation by
`g` carries it to the image of `(1 + a)^d κ` in `O[y]`, which is `u_A y`. The centralizer measures
transported from a Haar measure on `(∏ T_i)ˣ` correspond under `g` and scalar extension, so the
hypothesis gives the equality of orbital integrals required by `germ_value_of_sliceMatching`.

## Origin

See the module `PowerShiftGermTransfer` and J. Arthur and L. Clozel, *Simple Algebras, Base
Change, and the Advanced Theory of the Trace Formula* (1989), Chapter 1, §3.
