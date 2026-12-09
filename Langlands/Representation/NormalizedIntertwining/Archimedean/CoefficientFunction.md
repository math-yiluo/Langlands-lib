# The coefficient function of a pair of induced vectors

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.CoefficientFunction`.
Notation: `B` a block shape of `N`, `σ` a permutation of its blocks, `σB = permutedShape B σ`,
`w = weylRepresentative F B σ`, `K = unitaryCompact F N`, `slice B s φ z` the value at `z` of a
function `φ` on `GL_N(F)` for the parameter `s`, a function on the block Levi `M` (module
`Basic`), and `κ` a smooth Iwasawa factor (`LeviTensor.CompactFactor`, module `LeviIwasawa`),
with `z = p(z) κ(z)`, `p(z)` in the standard parabolic `P_B` and `κ(z) ∈ K`, and `m(z) =
κ.leviPart B z` the Levi part of `p(z)`.

## Pulling functions back from the Levi of `σB`

- `leviPullback σ a = (m ↦ a(σ m))`, `σ m = permutedLevi B σ m`, with the linear map
  `leviPullbackLinear`.
- `leviPullback_kFiniteProduct`, `leviPullback_mem`: it carries `kFiniteLeviProduct (σπ)` to
  `kFiniteLeviProduct π`.
- `apply_eq_apply_leviPullback`: if `H₀(⊗ v_i, ⊗ w_i) = ∏ h_i(v_i, w_i)` and
  `H(⊗ v_i, ⊗ w_i) = ∏ h_{σ⁻¹ i}(v_i, w_i)`, then `H(a, b) = H₀(leviPullback a, leviPullback b)` on
  `kFiniteLeviProduct (σπ)`.

## Slices through the smooth Iwasawa decomposition

- `eq_unipotent_mul_levi_mul_part`: `z = u ι(m(z)) κ(z)` with `u` in the unipotent radical
  `U_B` (`unipotentPart_mem_unipotentSubgroup`).
- `slice_eq_compactFactor`: for `φ` invariant under `U_B`,
  `slice B s φ z = χ_s(m(z)) · R(m(z)) (slice B s φ κ(z))`, `χ_s = inducingCharacter B s`, by
  the Library's `slice_unipotent_levi_mul`.
- `unipotent_invariant_of_mem_inducedSpace`: functions of `I(π, s)` are invariant under `U_B`.
- `exists_slice_expansion_mem`: for a `K`-finite `u ∈ I(π, s)` there are points `x_g` and
  functions `e_g` in the span of the slices of `u` at the points of `K` with
  `slice B s u k = ∑_g u(x_g k) e_g` for all `k ∈ K` (interpolation in the finite-dimensional
  span of the right `K`-translates of `u`, `RealLeviProducts.exists_interp`).

## The coefficient function

For `g` a function on `GL_N(F)` and the parameter `s'` of `σB`,
`gValue σ s' g z = leviPullback σ (slice σB s' g (w z))`, the value of `g` at `w z` read on the
Levi of `B`. Given an expansion `slice B s f k = ∑_a f(x_a k) (E a).toFun` on `K` with tensor
data `E a`,

```
coefficientFunction κ σ s s' x E f g z
  = χ_s(m(z)) ∑_a f(x_a κ(z)) conj((E a).eval (R(m(z)⁻¹) (gValue z))).
```

`coefficientFunction_eq`: let the measures `μK i` on the compact blocks be finite (and
σ-finite). If `gValue z = c · R(y) Du.toFun` for a tensor datum `Du`, then the
coefficient function at `z` is `conj(c) · Du.eval (R(y⁻¹) (slice B s f z))`. This is
`TensorDatum.pairing_eq` (module `LeviOrbitFunctional`) for
`slice B s f z = χ_s(m(z)) R(m(z)) (∑_a f(x_a κ(z)) (E a).toFun)`. So the coefficient function is
the pairing of the value of `g` at `w z` with the value of `f` at `z`, computed through one
explicit representation of the value of `f`, and it agrees with the pairing computed through
any representation of the value of `g`.

## Mathematical content

The function `z ↦ ⟨g(w z), f(z)⟩` is the integrand through which the Library proves the
unnormalized adjoint identity from the bridge `BlockMatrixCoefficientStatement` (module
`UnnormalizedAdjointReductionProof`). This construction belongs to the Lean development; the
adjoint property itself, for the normalized operators, is stated without proof in
Mœglin–Waldspurger 1989, §I.1 (4), printed pp. 607–608. The explicit formula
through `κ` gives continuity (module `CoefficientContinuity`), and the identity
`coefficientFunction_eq` gives its invariance, covariance and evaluations (module
`CoefficientProperties`).
