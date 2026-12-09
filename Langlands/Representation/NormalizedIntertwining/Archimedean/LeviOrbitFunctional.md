# Orbit functionals on a block Levi subgroup

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.LeviOrbitFunctional`.
`F` is `ℝ` or `ℂ` (an `RCLike` field), `B` a block shape of `N` with blocks of sizes `n_i`,
`M = B.Levi F = ∏_i GL_{n_i}(F)`, `K_i = unitaryCompact F n_i` with its Borel σ-algebra and a
measure `μK i`. The module `BlockMatrixCoefficients` defines the block orbit functional
`orbitFunctional μK θ φ = ∑_y ∫_{K_n} θ_y(k) φ(y k) dk` of a finitely supported family `θ` of
continuous functions on `K_n` indexed by points `y` of `GL_n(F)`. This module takes products of
such functionals over the blocks and uses them to represent the forms `H` on the tensor
products of `K`-finite functions.

## Levi orbit functionals

- `LeviOrbitFamily F B`: one block family `θ_i` for every block.
- `leviOrbitFunctional μK θ Φ = ∑_y ∫_{∏ K_i} (∏_i θ_i(y_i)(k_i)) Φ(y k) dk`, the sum over the
  points `y` of the product of the supports, for a function `Φ` on `M`.
- `leviOrbitFunctional_prod`: for σ-finite measures `μK i`, on a product `Φ(m) = ∏_i φ_i(m_i)`
  it is the product of the block orbit functionals (`integral_fintype_prod_eq_prod`).
- `leviOrbitFunctional_add`, `_sum` (for finite measures `μK i`), `_smul`, `_zero`: linearity
  on continuous functions (the integrands are continuous on the compact group `∏ K_i`, hence
  integrable for finite measures, `integrable_leviOrbitIntegrand`).
- `rightShift x φ = φ(· x)`, with `rightShift_rightShift`, `rightShift_smul`, `rightShift_one`.

## Tensor data

Let `π` be blocks of `B`, `h i` invariant positive forms on the `K`-finite vectors of `π i`, and
`kFiniteProduct π v = (m ↦ ∏_i v_i(m_i))`. In `apply_eq_eval`, `eval_rightShift`,
`eval_rightShift_symm`, `norm_eval_rightShift_le` and `pairing_eq` the measures `μK i` are finite
(and σ-finite).

- `TensorTerm μK h`: a coefficient `c`, block vectors `v_i`, and block families `θ_i` with
  `h_i(v_i, w) = orbitFunctional (μK i) θ_i w` for every `K`-finite `w` of `π i`.
- `TensorDatum μK h`: finitely many terms; `toFun = ∑_a c_a ⊗_i v_{a,i}` and
  `eval Φ = ∑_a conj(c_a) leviOrbitFunctional μK θ_a Φ`.
- `exists_tensorDatum`: if every `h_i(u, ·)` is represented by a block family (part (i) of the
  bridge statement `BlockMatrixCoefficientFor`), every function of `kFiniteLeviProduct π` (the
  span of the functions `kFiniteProduct π v`) is `D.toFun` for a tensor datum `D`.
- `TensorDatum.apply_eq_eval`: if `H(⊗ v_i, ⊗ w_i) = ∏_i h_i(v_i, w_i)`, then
  `H(D.toFun, ψ) = D.eval ψ` for every `ψ ∈ kFiniteLeviProduct π`.
- `TensorDatum.eval_rightShift`: `D.eval (rightShift x E.toFun)` is the double sum over the terms
  of `D` and `E` of `conj(c_a) d_b ∏_i orbitFunctional θ_{a,i} (v_{b,i}(· x_i))`.
- `TensorDatum.eval_rightShift_symm`: under the symmetry (ii) of the bridge statement,
  `D.eval (R(x) E.toFun) = conj (E.eval (R(x⁻¹) D.toFun))`.
- `TensorDatum.bound` and `TensorDatum.norm_eval_rightShift_le`: under the bound (iii) of the
  bridge statement, `‖D.eval (R(x) E.toFun)‖` is bounded by `D.bound E`, independently of `x`.
- `TensorDatum.combine c D`: the datum of `∑_a c_a D_a.toFun`, with `combine_toFun` and
  `combine_eval` (`eval` is conjugate-linear in the datum).
- `TensorDatum.pairing_eq`: if `a = c R(x) u` and `b = d R(y) v` for functions `u`, `v` with
  tensor data `Du`, `Dv`, then `d conj(Dv.eval (R(y⁻¹) a)) = conj(c) Du.eval (R(x⁻¹) b)`. So
  the number `conj(c) Du.eval(R(x⁻¹) b)` does not depend on the representation of `a`; it is the
  coefficient pairing of `a` and `b`.

## Mathematical content

For an irreducible unitarizable block, the form `h(u, ·)` on `K`-finite vectors realized as
functions on `GL_n(F)` is a finite sum of integrals of the function against continuous
functions on `K`-orbits, and the resulting functionals on right translates satisfy the
Hermitian symmetry and the Cauchy–Schwarz bound of matrix coefficients of a unitary
representation; these are the three parts of `BlockMatrixCoefficientFor`, which this module
uses as hypotheses. The pairing of `pairing_eq` extends the form `H₀ = ⊗ h_i` from the tensor
products of `K`-finite functions to their right translates by the Levi. It is the pairing
`⟨g(w z), f(z)⟩` through which the Library proves the unnormalized adjoint identity from the
bridge (module `UnnormalizedAdjointReductionProof`). This pairing and its use belong to the Lean
development; the adjoint property itself, for the normalized operators, is stated without
proof in Mœglin–Waldspurger 1989, §I.1 (4), printed pp. 607–608.
