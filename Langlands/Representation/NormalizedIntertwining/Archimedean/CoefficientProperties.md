# Invariance, covariance and evaluations of the coefficient function

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.CoefficientProperties`.
Notation as in `CoefficientFunction`; `Ψ = coefficientFunction κ σ s s' x E f g` with the
expansion `slice B s f k = ∑_a f(x_a k) (E a).toFun` on `K`, `f` invariant under `U_B` and `g`
invariant under `U_{σB}`. The hypothesis `hii` is the symmetry (ii) of the bridge statement
`BlockMatrixCoefficientFor` for the blocks of `π`. Where the tensor data are evaluated, the
measures `μK i` on the compact blocks are finite (and σ-finite).

## Slices under left translation

- `slice_unipotent_mul`: `slice B s φ (u z) = slice B s φ z` for `u ∈ U_B`, `φ` invariant under
  `U_B` (`levi_conj_mem_unipotentSubgroup`).
- `slice_levi_mul`: `slice B s φ (ι(m₀) z) = χ_s(m₀) · R(m₀)(slice B s φ z)`.
- `blockNorm_mul`, `inducingCharacter_mul_compact`: `χ_s(y q) = χ_s(y)` for `q` in the compact
  Levi.
- `apply_eq_conj_apply`: a sesquilinear `H₀` with `H₀(⊗ v_i, ⊗ w_i) = ∏ h_i(v_i, w_i)` is
  Hermitian on `kFiniteLeviProduct π`, the forms `h_i` being Hermitian.

## The coefficient function

- `gValue_rep`: if the slices of `g` at the points of `K` lie in `kFiniteLeviProduct (σπ)` and the
  forms are represented by block orbit data, then `gValue z = c · R(y) Du.toFun` for some `c`, `y`
  and tensor datum `Du`: by `slice_eq_compactFactor` for the shape `σB` at `w z`, the
  surjectivity of `permutedLevi`, and `exists_tensorDatum`.
- `coefficientFunction_common_mul`: `Ψ(c z) = Ψ(z)` for `c ∈ U_B` with `w c w⁻¹ ∈ U_{σB}`.
- `coefficientFunction_levi_mul`: for `s' = σ(−s̄)`,
  `Ψ(ι(m) z) = commonRadicalModulus B σ m · Ψ(z)`. The value of `g` at `w ι(m) z = ι'(σ m) w z`
  is `χ'(σ m) R(m)` of its value at `w z`, the value of `f` at `ι(m) z` is `χ_s(m) R(m)` of its
  value at `z`, and `conj χ'(σ m) χ_s(m)` is the modulus (`conj_inducingCharacter_mul`).
- `coefficientFunction_of_gValue_eq`: if `gValue z = Du.toFun`, then
  `Ψ(z) = Du.eval (slice B s f z)`.
- `coefficientFunction_of_slice_eq`: if `slice B s f z = Df.toFun`, then
  `Ψ(z) = conj (Df.eval (gValue z))` (`TensorDatum.pairing_eq`).

## Mathematical content

These are the properties of `z ↦ ⟨g(w z), f(z)⟩` that the exchange of the radical integrals
(`RadicalExchangeFor`) requires: invariance under the common radical of `P_B` and
`w⁻¹ P_{σB} w`, and covariance under the Levi with the modulus of that radical. They belong to
the Library's proof of the unnormalized adjoint identity from the bridge (module
`UnnormalizedAdjointReductionProof`); the adjoint property itself, for the normalized operators,
is stated without proof in Mœglin–Waldspurger 1989, §I.1 (4), printed pp. 607–608.
