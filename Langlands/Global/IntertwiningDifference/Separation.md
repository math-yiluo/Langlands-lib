# Separating exponential roots from the roots of a polynomial

`exists_real_smul_eval_exp_ne_zero`: let `f ≠ 0` be a complex polynomial, `E` a complex vector
space, and, for `j` in a finite index type, let `aⱼ ≠ 0` be complex numbers and `Lⱼ` complex linear
forms on `E`. Let `λ₀ ∈ E` and suppose that `Lⱼ λ₀ = cⱼ` for real numbers `cⱼ ≠ 0`. Then there is a
real `s` such that `f(aⱼ exp(Lⱼ(s λ₀))) ≠ 0` for every `j`.

The statement `IntertwiningConstantTermDifferenceStatement`, which formalizes the difference
operator of J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*, J. Amer. Math. Soc. 37 (2024), §8.5, pp. 224–225, asks for a parameter at which no root of the
difference operator is a root of the fixed polynomial `f`. This lemma supplies such a parameter
when the roots have the exponential form above.

## Proof

For fixed `j` and a complex number `z`, the set of real `s` with `|aⱼ| e^{s cⱼ} = |z|` has at most
one element, because `|aⱼ| > 0`, the real exponential is injective and `cⱼ ≠ 0`. The union of these
sets over `j` and over the finitely many roots `z` of `f` is therefore finite, and since `ℝ` is
infinite some real `s` lies outside it. If `aⱼ exp(Lⱼ(s λ₀))` were a root `z` of `f` for this `s`,
taking absolute values and using `Lⱼ(s λ₀) = s cⱼ` would give `|aⱼ| e^{s cⱼ} = |z|`, placing `s` in
the union.
