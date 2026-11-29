# The field with involution of a conjugate-reciprocal polynomial

Module: `Langlands.Algebra.CentralSimple.NumberFieldUnitaryNormTorusAssembly`, namespace
`Langlands.CentralSimple.NormTorus`.

This module carries out the algebraic part of the construction in the proof of Theorem 6.28 of
Platonov and Rapinchuk, *Algebraic Groups and Number Theory* (1994), printed p. 366 (PDF
p. 376), source `platonov-rapinchuk-1994-algebraic-groups-number-theory`: for a polynomial
`f` satisfying the relations (6.44), the algebra `P = L[t]/(f)` carries an involution `σ` with
`σ|_L = τ` and `σ(t) = t⁻¹`, and the class `x` of `t` satisfies `x σ(x) = 1` and has norm `y`.
Evaluation at a unitary local root of `f` gives an involution-preserving map. Independence
of the first `n` powers of the root, starting with `1`, over the completed coefficient
algebra makes this map injective. Here `L`, `K`, `y` of the book are `E`, `F`, `z`.

## Conjugate-reciprocal polynomials

Let `E/F` be a separable quadratic extension with nontrivial automorphism
`conjugation F E` (written `e ↦ ē`). `IsConjRecip z n g` says
`g.coeff (n - i) = (-1) ^ n * z * ē(g.coeff i)` for `i ≤ n`. For a monic `g` of natural degree
`n` this is (6.44) with `a₀ = (-1)ⁿ z` in the convention `g = ∑ gᵢ Xⁱ`;
`coeff_zero_eq_of_isConjRecip` gives `g.coeff 0 = (-1)ⁿ z`.

## The involution of `E[t]/(g)`

Assume `g` monic of natural degree `n`, conjugate-reciprocal for `z ≠ 0`, and irreducible
(`Fact (Irreducible g)`, so that `AdjoinRoot g` is a field).

* `root_ne_zero`: the root `t` is nonzero, since `g(0) = (-1)ⁿ z ≠ 0`.
* `eval₂_root_inv`: `g` vanishes at `t⁻¹` after conjugating its coefficients. The proof
  multiplies by `tⁿ`, reflects the sum over `0 ≤ k ≤ n` and uses
  `ē(g_{n-k}) = ((-1)ⁿ z)⁻¹ g_k`, which gives `tⁿ · ḡ(t⁻¹) = ((-1)ⁿ z)⁻¹ g(t) = 0`.
* `conjRingHom` is `AdjoinRoot.lift` of `e ↦ ē` with `t ↦ t⁻¹`; `conjRingHom_conjRingHom`
  shows it is an involution (two ring maps out of `AdjoinRoot g` agreeing on `E` and on `t`
  agree, `AdjoinRoot.ringHom_ext`). `conjAlgHom` is the same map as an `F`-algebra map, and
  `involution` the resulting `FirstKindInvolution F (AdjoinRoot g)` (anti-multiplicativity is
  multiplicativity because `AdjoinRoot g` is commutative).
* `involution_algebraMap`: the involution acts on `E` by conjugation.
* `root_mul_involution_root`: `t · σ(t) = 1`.
* `norm_root`: `Algebra.norm E t = z`. With the power basis `AdjoinRoot.powerBasis'`, the
  minimal polynomial of `t` is `g` (`AdjoinRoot.minpoly_root`), and
  `Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly` gives `(-1)ⁿ g(0) = z`.
* `finrank_adjoinRoot`: `finrank E (AdjoinRoot g) = n`.

## Local evaluation at unitary roots

Let `B` be an `E`-algebra that is an `F`-algebra through `E`, and `K` a commutative
`F`-algebra. `incl K : E → K ⊗[F] B` is `e ↦ 1 ⊗ e`; its values are central
(`incl_commute`), and it is the composite of `e ↦ 1 ⊗ e` into `K ⊗[F] E` with
`ψ = Algebra.TensorProduct.map (AlgHom.id K K) (IsScalarTower.toAlgHom F E B)`
(`incl_eq_map_comp`). For `y ∈ K ⊗[F] B` with `g.eval₂ (incl K) y = 0`:

* `rootHom y hy : AdjoinRoot g →+* K ⊗[F] B` is evaluation at `y`, obtained by
  `Ideal.Quotient.lift` from `Polynomial.eval₂RingHom'` (the target need not be commutative;
  the coefficients commute with `y`). `rootAlgHom` is the same map as an `F`-algebra map.
* `embedding y hy : K ⊗[F] AdjoinRoot g →ₐ[K] K ⊗[F] B` is
  `Algebra.TensorProduct.lift` of `K → K ⊗[F] B` and `rootAlgHom`. It is the identity on `E`
  (`embedding_one_tmul_algebraMap`).
* `embedding_injective`: if `∑_{i<n} ψ(cᵢ) yⁱ = 0` only for `c = 0`, the evaluation map is
  injective. Expand an element in the `K`-basis `1 ⊗ (b j • tⁱ)` of `K ⊗[F] AdjoinRoot g`
  (`Module.Basis.smulTower` of an `F`-basis `b` of `E` and the power basis, then
  `Algebra.TensorProduct.basis`); its image is `∑ᵢ ψ(cᵢ) yⁱ` with
  `cᵢ = ∑ⱼ rⱼᵢ • (1 ⊗ b j)`, so all `cᵢ` vanish and then all coordinates `rⱼᵢ` vanish.
* `rootHom_involution` and `embedding_involution`: if `τ` is an `F`-linear involution of `B`
  acting on `E` by conjugation and `y τ_K(y) = 1`, then the evaluation map intertwines
  `σ.baseChange K` and `τ.baseChange K`. The map `p ↦ τ_K(rootHom p)` is a ring map because the
  source is commutative; it agrees with `rootHom ∘ σ` on `E` by the hypothesis on `τ`, and on
  `t` because `rootHom(t⁻¹)` is a two-sided inverse of `y`, hence equal to `τ_K(y)`. On pure
  tensors the claim then follows from the `K`-linearity of `τ_K`.
