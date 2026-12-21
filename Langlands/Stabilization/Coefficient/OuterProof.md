# Proof of the matrix bound for the outer automorphism group

Module `Langlands.Stabilization.Coefficient.OuterProof`. It proves
`Langlands.Stabilization.Coefficient.OuterFiniteStatement` (module
[`Langlands.Stabilization.Coefficient.Outer`](Outer.md)) as the theorem
`Langlands.Stabilization.Coefficient.outerFinite`.

## Statement

Let `D` be an endoscopic datum for a twisted matrix L-group `L` of degree `n`, with endoscopic
dual `D.dual = Ĝ' ⊆ GL_n(ℂ)`. Suppose `HasDiagonalCartan D.dual`: there are a subgroup
`T ⊆ Ĝ'` and a matrix `b` with `b t b⁻¹` diagonal for every `t ∈ T`, such that

* every `x` in the matrix normalizer of `Ĝ'` has some `h ∈ Ĝ'` with `h x` normalizing `T`, and
* every `x` normalizing `Ĝ'` and centralizing `T` acts on `Ĝ'` like conjugation by some
  element of `Ĝ'`.

Then the group `D.Out = D.aut ⧸ D.outKernel` is finite and `Nat.card D.Out ≤ n ^ n`. The
statement holds for every `n`, including `n = 0`, where the bound is `0 ^ 0 = 1`.

## Proof

The proof builds a function from `D.Out` to the finite type `Fin n → Fin n`, which has `n ^ n`
elements, and shows that it is injective.

1. **Automorphisms normalize `Ĝ'`.** For `x ∈ D.aut`, `EndoscopicDatum.conj_mem_dual` gives
   `x g x⁻¹ ∈ Ĝ'` for `g ∈ Ĝ'`. Applied to `x⁻¹ ∈ D.aut` it gives the converse inclusion. So
   `x` lies in the normalizer of `Ĝ'`.

2. **Normalizing representatives and row choices.** By the first property of
   `HasDiagonalCartan`, choose for each `x ∈ D.aut` an element `h(x) ∈ Ĝ'` such that
   `n(x) = h(x) x` normalizes `T`. The matrix `b n(x) b⁻¹` is invertible, so no row of it is
   zero (`OuterProof.exists_ne_zero`, by `Matrix.det_eq_zero_of_row_eq_zero`). Choose for each
   row `i` a column `σ_x(i)` with `(b n(x) b⁻¹)_{i, σ_x(i)} ≠ 0`. This defines
   `σ_x : Fin n → Fin n`.

3. **The row choice determines the action on `T`.** Let `t ∈ T`, and set `m = b n(x) b⁻¹`,
   `d = b t b⁻¹`, `d' = b (n(x) t n(x)⁻¹) b⁻¹`. Both `d` and `d'` are diagonal, since
   `n(x) t n(x)⁻¹ ∈ T`, and `d' m = m d`. Comparing the `(i, j)` entries gives
   `d'_{ii} m_{ij} = m_{ij} d_{jj}`. Taking `j = σ_x(i)` gives `d'_{ii} = d_{σ_x(i) σ_x(i)}`
   (`OuterProof.diag_entry_eq`). Hence
   `b (n(x) t n(x)⁻¹) b⁻¹ = diag(d_{σ_x(1) σ_x(1)}, …, d_{σ_x(n) σ_x(n)})`
   (`OuterProof.conj_val_eq`).

4. **Equal row choices give equal outer classes.** Let `x, y ∈ D.aut` with `σ_x = σ_y`, and
   write `n₁ = n(x)`, `n₂ = n(y)`.

   * By step 3, `n₁ t n₁⁻¹ = n₂ t n₂⁻¹` for all `t ∈ T`. Hence `c = n₂⁻¹ n₁` centralizes `T`.
   * `c` normalizes `Ĝ'`, because `x`, `y`, `h(x)` and `h(y)` do. By the second property of
     `HasDiagonalCartan`, there is `k ∈ Ĝ'` with `c g c⁻¹ = k g k⁻¹` for all `g ∈ Ĝ'`.
   * Put `ℓ = x⁻¹ (h(x)⁻¹ h(y)) x`. It lies in `Ĝ'` by step 1, and `y⁻¹ x = c ℓ`.
   * Then for `g ∈ Ĝ'`,
     `(y⁻¹ x) g (y⁻¹ x)⁻¹ = c (ℓ g ℓ⁻¹) c⁻¹ = (k ℓ) g (k ℓ)⁻¹` with `k ℓ ∈ Ĝ'`.

   So `y⁻¹ x ∈ D.outKernel`. Since `D.outKernel` is a subgroup, so is its inverse `x⁻¹ y`, and
   `x` and `y` have the same image in `D.Out`.

5. **Conclusion.** Define `f : D.Out → (Fin n → Fin n)` by `f(q) = σ_{q.out}`, where `q.out`
   is a chosen representative of `q` in `D.aut`. Step 4 shows that `f` is injective. Hence
   `D.Out` is finite (`Finite.of_injective`) and
   `Nat.card D.Out ≤ Nat.card (Fin n → Fin n) = n ^ n` (`Nat.card_le_card_of_injective`,
   `Nat.card_fun`).

The proof does not use the inclusion `T ⊆ Ĝ'` from `HasDiagonalCartan`. Of the datum `D` it
uses only step 1 and the definitions of `D.aut`, `D.outKernel` and `D.Out` in
`Langlands.Endoscopy.Data.Basic`.

## Auxiliary lemmas

The namespace `Langlands.Stabilization.Coefficient.OuterProof` contains three matrix lemmas
used above.

* `diag_entry_eq`: if `d`, `d'` are diagonal and `d' m = m d`, then `m i j ≠ 0` implies
  `d' i i = d j j`.
* `exists_ne_zero`: every row of an element of `ComplexGL n` has a nonzero entry.
* `conj_val_eq`: the formula of step 3 for `b (n' t n'⁻¹) b⁻¹`, given a choice `s` of nonzero
  entries in the rows of `b n' b⁻¹` and the diagonality of `b t b⁻¹` and
  `b (n' t n'⁻¹) b⁻¹`.
