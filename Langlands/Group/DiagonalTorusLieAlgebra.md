# The Lie algebra of a diagonalized complex dual torus

The module `Langlands.Group.DiagonalTorusLieAlgebra` (namespace `Langlands.Group.DiagonalTorusLie`)
describes the complex Lie algebra of a torus in `GL_n(ℂ)` that is given as the image of the
complex character group of a lattice. Let `X` be an additive commutative group, the lattice, and
let `j : (Multiplicative X →* ℂˣ) →* GL_n(ℂ)` be a homomorphism from the characters of `X`. The
torus is diagonalized: for an invertible matrix `p` and weights `w : Fin n → X`,

    p · j z · p⁻¹ = diag (z (w 1), …, z (w n))     for every character z.

This is the shape of a dual torus embedding in `Langlands.Stabilization.Elliptic.IsDualEmbedding`.
The Lie algebra of a polynomially defined subgroup is `lieAlgebra` from
`Langlands.Group.MatrixGroupLieAlgebra`: the matrices `Y` with `exp (t Y)` in the group for every
real `t`.

## Characters of a lattice

- `expChar H` is the character `x ↦ exp (H x)` attached to an additive map `H : X →+ ℂ`.
- `exists_expChar_eq`: for a free lattice, every character `z` is `expChar H` for some `H`. Take
  `H` on a basis to be a logarithm of `z`.
- `eq_of_forall_addMonoidHom`: for a free lattice, additive maps to `ℂ` separate points. This
  follows from `exists_expChar_eq` and
  `Langlands.Stabilization.Elliptic.DualRealization.eq_of_forall_char`, which says characters
  separate points.
- `eq_zero_of_forall_exp_real_mul_eq_one`: if `exp (t c) = 1` for every real `t`, then `c = 0`.
  Taking `t = 1/‖c‖` gives `2πik` of norm `1`, which is impossible for an integer `k`.

## The torus Lie algebra

- `torusLie p w : (X →+ ℂ) →ₗ[ℂ] Mat` sends `H` to `p⁻¹ · diag (H (w i)) · p`. By
  `expUnit_torusLie`, `exp (torusLie p w H) = j (expChar H)`.
- `torusLie_mem`: every `torusLie p w H` lies in `lieAlgebra j.range hS`.
- `exists_torusLie_eq`: every element `Y` of `lieAlgebra j.range hS` is `torusLie p w H` for some
  `H`. This needs `j` injective. By `MatrixTorusFixingInner.conj_mem_offDiagZero`, `p Y p⁻¹` is a
  diagonal matrix `diag y`. For every real `t`, `exp (t Y)` lies in the torus, so some character
  `z` has `z (w i) = exp (t y_i)` for each `i`. The weights generate `X`
  (`DualRealization.closure_weights_eq_top`), so `φ : ℤⁿ → X`, `e_i ↦ w i`, is surjective. Its
  kernel lies in the kernel of `ψ : ℤⁿ → ℂ`, `e_i ↦ y_i`: if `Σ c_i w_i = 0`, then
  `exp (t Σ c_i y_i) = 1` for all real `t`, so `Σ c_i y_i = 0` by
  `eq_zero_of_forall_exp_real_mul_eq_one`. The induced map `H : X → ℂ` has `H (w i) = y_i`.
- `torusLie_injective`: `torusLie p w` is injective, since an `H` vanishing on the weights
  vanishes on the subgroup they generate, which is `X`.
- `isConnected_range`: for a free lattice, the torus `j.range` is the image of its Lie algebra
  under `exp` (by `exists_expChar_eq` and `expUnit_torusLie`), so it is connected.
- `isCartanSubalgebra`: let `G` be a polynomially defined group containing the torus, in which
  the torus is its own centralizer (`G ⊓ centralizer (j.range) = j.range`). For a free lattice,
  the Lie algebra of the torus, as a subalgebra of `lieAlgebra G hG`, is a Cartan subalgebra.
  This is `MatrixTorusFixingInner.isCartanSubalgebra_torus` applied with `isConnected_range`.
- `torusCartanEquiv`: the linear equivalence `(X →+ ℂ) ≃ₗ[ℂ]` (Lie algebra of the torus inside
  `lieAlgebra G hG`) given by `torusLie`. It is bijective by `torusLie_injective` and
  `exists_torusLie_eq`. By `coe_torusCartanEquiv`, its underlying matrix is `torusLie p w H`.
