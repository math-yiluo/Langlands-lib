# Kernels of nonzero elements of a graded sl₂ triple

Module `Langlands.Algebra.GradedSl2Kernel`.

Let `k` be a field and `V` a finite-dimensional `k`-vector space with a grading
`V = ⨁ₙ Aₙ` (`n ∈ ℤ`, supported in `[-d, d]`) and operators `E`, `F` satisfying
`Langlands.Algebra.IsGradedSl2 A E F d`: `E` raises the degree by one, `F` lowers it by one,
and `H = EF - FE` acts by `2n` on `Aₙ`. The module proves that, when the characteristic of
`k` is `0` or larger than `2d`, every nonzero element `aE + bH + cF` of the span of the
triple, with coefficients in any field extension `K` of `k`, has a kernel on `K ⊗_k V` of
dimension at most `dim_k A₀`.

This is elementary sl₂ representation theory. When `V` is a Lie algebra
graded by the eigenvalues of `ad h` for an sl₂-triple whose degree-zero piece has dimension
the rank, it says that every nonzero element of the span of the triple, over every
extension field, has a centralizer of dimension at most the rank.

## Main statement

```lean
theorem Langlands.Algebra.IsGradedSl2.finrank_ker_baseChange_le
    {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
    {A : ℤ → Submodule k V} {E F : Module.End k V} {d : ℕ}
    (K : Type w) [Field K] [Algebra k K]
    [FiniteDimensional k V] (h : IsGradedSl2 A E F d)
    (hc : ringChar k = 0 ∨ 2 * d < ringChar k)
    (a b c : K) (habc : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    finrank K (LinearMap.ker (a • E.baseChange K + b • (E * F - F * E).baseChange K +
      c • F.baseChange K)) ≤ finrank k (A 0)
```

The field `K` is explicit in `h.finrank_ker_baseChange_le K hc a b c habc`.

## Supporting results

* `finrank_ker_le_of_leading` (leading-term comparison). Let `U` be a finite-dimensional
  `K`-vector space with submodules `B N` and a filtration `G N` (`N ∈ ℤ`) such that
  `G N = B N ⊔ G (N - 1)`, `G N₀ = ⊥` and `G N₁ = ⊤` for some `N₀ ≤ N₁`. Let `T` be an
  endomorphism of `U` and `W` a submodule. Suppose that for every `N`, every `x ∈ B N` and
  every `w ∈ G (N - 1)` with `T (x + w) = 0`, there is `w' ∈ G (N - 1)` with `x + w' ∈ W`.
  Then `dim ker T ≤ dim W`.
* Base change along a field extension `K / k`:
  `baseChange_sup_eq` (`(p ⊔ q)_K = p_K ⊔ q_K`), `finrank_baseChange_submodule`
  (`dim_K p_K = dim_k p`), `range_baseChange_eq` (`range (f_K) = (range f)_K`),
  `finrank_ker_baseChange` (`dim_K ker (f_K) = dim_k ker f`), `baseChange_mem_of_mapsTo`
  (a map sending `p` into `q` sends `p_K` into `q_K`), and `baseChange_apply_of_eq_smul`
  (a map acting by `μ` on `p` acts by `μ` on `p_K`).
* The degree filtration `IsGradedSl2.filt A N = ⨆_{n ≤ N} Aₙ`, with
  `filt_succ` (`filt A N = A N ⊔ filt A (N - 1)`), `filt_eq_bot` (`filt A (-(d + 1)) = ⊥`),
  `filt_eq_top` (`filt A d = ⊤`), `disjoint_filt` (`A (N + 1)` and `filt A N` are disjoint),
  its stability under `E` (raising the index by one), `F` and `H`, and the base-changed
  versions `filt_baseChange_succ` and `disjoint_baseChange_filt`.
* `two_mul_intCast_ne_zero`: under the characteristic hypothesis, `2N ≠ 0` in `k` for
  `0 < |N| ≤ d`.

## Proof

Write `T = aE_K + bH_K + cF_K`, where `E_K` denotes `E.baseChange K`, and so on. All three
cases apply the leading-term comparison to `U = K ⊗_k V`, `B N = (A N)_K` and
`G N = (filt A N)_K`, from `N₀ = -(d + 1)` to `N₁ = d`.

1. **Case `a ≠ 0`** (`finrank_ker_baseChange_le_of_ne_zero`). Take `W = ker E_K`, whose
   dimension is `dim ker E = dim A₀` by `finrank_ker_baseChange` and
   `IsGradedSl2.finrank_ker_raise` (from `Langlands.Algebra.GradedSl2SplittingProof`). If
   `T (x + w) = 0` with `x ∈ (A N)_K` and `w ∈ (filt A (N - 1))_K`, then `a E_K x` equals
   `-(b H_K x + c F_K x + T w)`, which lies in `(filt A N)_K`, while `E_K x` lies in
   `(A (N + 1))_K`. These two submodules are disjoint, so `a E_K x = 0`, hence `x ∈ ker E_K`.
   The comparison applies with `w' = 0`.
2. **Case `a = c = 0`** (`finrank_ker_baseChange_comm_le`), so `b ≠ 0`. Take `W = (A 0)_K`,
   of dimension `dim A₀` by `finrank_baseChange_submodule`. Let `bH_K (x + w) = 0` with
   `x ∈ (A N)_K` and `w ∈ (filt A (N - 1))_K`. For `N = 0` the vector `x` already lies in
   `W`. For `|N| > d` the piece `A N` is zero, so `x = 0`. Otherwise `H_K x = 2N · x`, so
   `b · 2N · x = -b H_K w` lies both in `(A N)_K` and in `(filt A (N - 1))_K`, and it vanishes
   by disjointness. Since `b ≠ 0` and `2N ≠ 0` (`two_mul_intCast_ne_zero`), `x = 0`. In every
   case the comparison applies with `w' = 0`.
3. **Case `a = 0`, `c ≠ 0`.** The reversed grading `n ↦ A (-n)` with `E` and `F` exchanged
   satisfies `IsGradedSl2` (`IsGradedSl2.reverse`), and its commutator is `FE - EF = -H`.
   Rewriting `T = cF_K + (-b)(FE - EF)_K + 0 · E_K` reduces this case to case 1 for the
   reversed triple, whose degree-zero piece is again `A₀`.
