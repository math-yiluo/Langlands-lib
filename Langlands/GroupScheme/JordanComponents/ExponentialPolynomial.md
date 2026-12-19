# Exponential polynomials

The module `Langlands.GroupScheme.JordanComponents.ExponentialPolynomial`
introduces the algebra of exponential polynomials over a field `K` and proves
two facts about its evaluations. The module is internal infrastructure for the
proof of `Langlands.GroupScheme.JordanComponentsStatement`. All declarations
are in the namespace `Langlands.GroupScheme.JordanComponents`.

## Definitions

- `ExpPolyAlgebra K` is the monoid algebra `MonoidAlgebra K[X] Kˣ`. An element
  is a finite formal sum `∑ w [w] p_w` with `w ∈ Kˣ` and polynomials
  `p_w ∈ K[X]`. It stands for the function `(a, b) ↦ ∑ w p_w(b) w^a`.
- `expEval K a b : ExpPolyAlgebra K →ₐ[K] K`, for `a : ℕ` and `b : K`, is the
  `K`-algebra map sending `[w] p` to `p(b) * w ^ a` (`expEval_single`,
  `expEval_apply`). It is built with `MonoidAlgebra.liftNCAlgHom` from
  `Polynomial.aeval b` and the monoid map `w ↦ w ^ a`.
- `twistSeq w f` is the sequence `k ↦ f(k) w^k`, and `shift K` is the shift
  operator `(x_k) ↦ (x_{k+1})` on sequences `ℕ → K`. Both are used only in the
  independence proof.

## Results

- `eq_zero_of_expEval_diag [CharZero K] (φ) (h : ∀ k : ℕ, expEval K k (k : K) φ = 0) :
  φ = 0`. An exponential polynomial whose diagonal values
  `k ↦ ∑ w p_w(k) w^k` vanish at every natural number `k` is zero.
- `isSemisimple_of_expEval_pow (Ω : Matrix ι ι (ExpPolyAlgebra K)) (T : Matrix ι ι K)
  (h : ∀ a : ℕ, (expEval K a 0).mapMatrix Ω = T ^ a) :
  Module.End.IsSemisimple (Matrix.toLin' T)`. If every power `T^a` is the
  value at `(a, 0)` of one fixed matrix of exponential polynomials, then `T`
  is semisimple. This holds over any field.

## Proofs

Independence. For `w ∈ Kˣ` and a polynomial `p`,
`(shift - w)^{deg p + 1}` kills `twistSeq w p` (`shift_sub_pow_twistSeq`). It
acts by `w^n` times the twisted iterated forward difference, and the
`(deg p + 1)`-st forward difference of a polynomial is zero. So
`twistSeq w p` lies in the maximal generalized eigenspace of `shift` for the
eigenvalue `w` (`twistSeq_mem_maxGenEigenspace`). Mathlib's
`Module.End.independent_maxGenEigenspace` says that these eigenspaces are
independent for distinct eigenvalues. So the vanishing of
`∑ w twistSeq w p_w` forces every summand to vanish. Since `w ≠ 0`, each
polynomial `p_w` is then zero at every natural number. In characteristic zero
it is the zero polynomial by
`Langlands.GroupScheme.UnipotentMatrix.polynomial_eq_zero_of_eval_natCast`.

Semisimplicity. Let `W` be the finite set of units `w` that occur in some
entry of `Ω`, and `q = ∏_{w ∈ W} (X - w)`. This polynomial is squarefree
because its roots are distinct. Write `aeval T q` as `∑ a q_a T^a` and use
the hypothesis on each `T^a`. Then `sum_coeff_mul_expEval` turns each entry
into `∑ w p_w(0) q(w)`, which is zero because `q(w) = 0` for `w ∈ W`. So
`q(T) = 0`. Mathlib's `Module.End.isSemisimple_of_squarefree_aeval_eq_zero`
concludes.

## Origin

These are standard facts about exponential polynomials, i.e. the solutions of
linear recurrences with constant coefficients. The proofs use generalized
eigenspaces of the shift operator and the squarefree-polynomial criterion for
semisimplicity. This module asserts no new literature result.
