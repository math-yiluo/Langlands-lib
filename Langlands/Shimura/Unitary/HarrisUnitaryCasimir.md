# The Casimir element of the norm-one Harris Lie algebra

Module `Langlands.Shimura.Unitary.HarrisUnitaryCasimir` (namespace `Langlands.Shimura`)
defines the Casimir operator of a Lie action of `𝔤 = HarrisUnitaryLieAlgebra n I`, the
complexified Lie algebra `∏_{i ∈ I} 𝔤𝔩_n(ℂ)` of the norm-one group
`G¹ = HarrisUnitaryGroup n I d`. It proves the algebraic identities needed to show that the
Casimir operator commutes with right translation and that, up to compact terms, it is a sum
of squares of real derivatives.

## Definitions

- `harrisUnitaryMatrixUnit n I i a b` (written `E^i_{ab}`): the element of `𝔤` whose factor
  `i` is the matrix unit `E_{ab}` (entry `1` at `(a, b)`) and whose other factors are `0`.
  `matrices_harrisUnitaryMatrixUnit` gives its entries,
  `harrisUnitaryLieAlgebra_eq_sum` expands every `X` as `∑ X^i_{ab} E^i_{ab}`, and
  `mul_harrisUnitaryMatrixUnit`, `harrisUnitaryMatrixUnit_mul` compute products with them.
- `harrisUnitaryCasimir π = ∑_i ∑_{a,b} π(E^i_{ab}) π(E^i_{ba})` for a Lie action
  `π : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ V` on a complex vector space `V`.
- `harrisUnitarySign n d i a` (written `ε^i_a`): `-1` if `i = d` and `a` is the last index
  `n - 1`, and `1` otherwise. These are the diagonal entries of the signature matrices
  `J_i = diag(ε^i_a)` of the archimedean hermitian forms: signature `(n - 1, 1)` at the
  distinguished factor `d` and definite at the others.
- `harrisUnitaryLieInvolution d X`: the involution `σ` of `∏_i M_n(ℂ)` defining the norm-one
  group (`harrisArchimedeanInvolution`), `X_i ↦ J_i X_i^* J_i`, transported to `𝔤`. It is
  additive and conjugate-linear (`harrisUnitaryLieInvolution_add`, `_smul`, `_zero`), and
  `mem_harrisUnitaryRealForm_iff` says that the real form `harrisUnitaryRealForm n I d` is
  `{X | σ X = -X}`.
- `harrisUnitarySquareFamily n I d k` for `k = (i, a, b, β) ∈ I × Fin n × Fin n × Bool`: the
  real part (`harrisUnitaryLieRealPart`) of `E^i_{ab}` when `β = false` and of `i E^i_{ab}`
  when `β = true`, an element of the real Lie model `HarrisUnitaryLieModel n I d`.

## Results

- `sum_bilinear_conj_harrisUnitaryMatrixUnit`: for every bilinear map `B` on `𝔤` and every
  unit `u` of the associative algebra `𝔤`,
  `∑ B(u E^i_{ab} u⁻¹, u E^i_{ba} u⁻¹) = ∑ B(E^i_{ab}, E^i_{ba})`. Expanding the conjugates
  in matrix units, the coefficients combine through `∑_a P_{pa} Q_{as} = δ_{ps}` for
  `P = u_i` and `Q = (u⁻¹)_i`.
- `harrisUnitaryCasimir_conj`: the case `B(X, Y) = π(X) π(Y)`.
- `harrisUnitaryCasimir_comm`: if an operator `R` on `V` satisfies
  `R π(X) = π(Ad(g) X) R` for all `X` (`HarrisUnitaryGroup.adjoint`), then `R` commutes with
  `harrisUnitaryCasimir π`.
- `matrices_harrisUnitaryLieInvolution`: `(σ X)^j_{pq} = ε^j_p conj(X^j_{qp}) ε^j_q`;
  `harrisUnitaryLieInvolution_matrixUnit`: `σ(E^i_{ab}) = ε^i_a ε^i_b E^i_{ba}`.
- `harrisUnitaryLieModelInclusion_realPart`: the real part of `X`, included back into `𝔤`,
  is `(X - σ X) / 2`.
- `span_harrisUnitarySquareFamily`: the family `harrisUnitarySquareFamily n I d` spans the
  real Lie model over `ℝ`. For `Y` in the model, write its inclusion as
  `∑ c^i_{ab} E^i_{ab}` and `c = Re c + (Im c) i`; the real part map is real-linear and
  returns `Y`.
- `sum_sq_harrisUnitarySquareFamily` (**sum of squares**): writing `Y_k` for the inclusion
  of `harrisUnitarySquareFamily n I d k` into `𝔤`,
  `∑_k π(Y_k)² = harrisUnitaryCasimir π - ∑_i ∑_{a,b} (1 + ε^i_a ε^i_b) π(E^i_{ab}) π(E^i_{ba})`.
  For fixed `(i, a, b)` and `s = ε^i_a ε^i_b`, the two members of the family are
  `(E - s E') / 2` and `i (E + s E') / 2` with `E = E^i_{ab}`, `E' = E^i_{ba}`, so the sum of
  the squares of their actions is `-(s/2)(π(E) π(E') + π(E') π(E))`. Summing over `(a, b)` and
  using the symmetry `(a, b) ↔ (b, a)` gives `-∑ s π(E^i_{ab}) π(E^i_{ba})`, which is the
  right-hand side.
- `harrisUnitaryMatrixUnit_mem_compactLie`: if `1 + ε^i_a ε^i_b ≠ 0` (equivalently
  `ε^i_a = ε^i_b`), then `E^i_{ab}` lies in the complexified compact Lie algebra
  `harrisUnitaryCompactLie n I d`, whose elements commute in the factor `d` with the
  signature matrix of signature `(n - 1, 1)`.

So on a space where the Casimir operator acts by a scalar `c`, the sum of squares of the real
derivatives `∑_k π(Y_k)²` equals `c` minus a combination of products of elements of the
complexified compact Lie algebra.

## Source

The Casimir operator follows N. Wallach, *Real reductive groups I*, Pure and Applied
Mathematics 132, Academic Press, 1988, §3.4.9, printed p. 85: for a nondegenerate invariant
form `B` and a basis `X_j` with dual basis `X^j` (`B(X_j, X^k) = δ_{jk}`), the Casimir
operator is `C = ∑ X_j X^j`. Here `B` is the trace form `B(X, Y) = ∑_i tr(X_i Y_i)` of
`∏_i 𝔤𝔩_n(ℂ)`, the basis is `(E^i_{ab})`, and its dual basis is `(E^i_{ba})`, so
`harrisUnitaryCasimir π` is the action of `C`. Wallach §1.6.5, printed p. 34, defines the
algebra `Z_G(𝔤_ℂ)` of `Ad(G)`-invariant elements of the enveloping algebra, in which `C`
lies; `harrisUnitaryCasimir_comm` is the operator form of this invariance. The signature
description of the real form is that of the Library's `harrisArchimedeanInvolution` and
`harrisUnitaryRealForm`. The sum-of-squares identity and the compact membership are
elementary computations derived here for the later admissibility argument.
