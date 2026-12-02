# Counting the affine roots of `GL_N` by their values at a point

Module `Langlands.Geometry.Building.PositiveDepth.GeneralLinear.AffineRootCount`, namespace
`Langlands.Geometry.Building.GeneralLinearPositiveDepth`.

`A : KPApartmentData (diagTorus F N) (localFieldOrder F)` is apartment data of the diagonal
torus of `GL_N` over a nonarchimedean local field `F`, `A.affineRoots` its affine roots (KP
Definition 6.3.4; Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*, 2023,
`kaletha-prasad-2023-bruhat-tits-new-approach`) and `c_{kl}(x) = rootValue A x k l` the root
values at a point `x` (module `Langlands.Geometry.Building.DepthZero.GeneralLinear.Valuation`).
The Library's `GeneralLinearParahoric.affineRoot_apply_eq` and
`GeneralLinearParahoric.exists_affineRoot_eq` say that the affine roots are exactly the
functions `y ↦ c_{kl}(y) + m` with `k ≠ l` and `m ∈ ℤ`.

## Declarations

- `eq_of_forall_sub_eq`: if `z_k - z_l = z_{k'} - z_{l'}` for all `z : Fin N → ℝ` and `k ≠ l`,
  then `(k, l) = (k', l')` (test with the indicator vectors of `k` and `l`).
- `eq_or_eq_swap_of_forall_sub_eq_zero_iff`: if `z_k - z_l` and `z_{k'} - z_{l'}` vanish for
  the same `z` and `k' ≠ l'`, then `(k', l')` is `(k, l)` or `(l, k)`.
- `apply_vadd_of_apply_eq`: translating the point by the vector with coordinates `z`
  (`exists_eval_coordCharacter`) changes `c_{kl} + m` by `z_k - z_l` (`rootValue_mk_vadd`).
- `eq_of_apply_eq_apply`: if an affine function is both `c_{kl} + m` and `c_{k'l'} + m'` with
  `k ≠ l`, then `(k, l, m) = (k', l', m')`.
- `rootFunction A k l m`: the affine root `y ↦ c_{kl}(y) + m` chosen by
  `exists_affineRoot_eq` (and `0` if `k = l`), with `rootFunction_mem` and
  `rootFunction_apply`.
- For real endpoints `r, s`, the formula in `card_affineRoots_Ico` is
  `#{ψ ∈ A.affineRoots | r ≤ ψ(x) < s} = Σ_{k ≠ l} (⌈s - c_{kl}(x)⌉ - ⌈r - c_{kl}(x)⌉).toNat`.
  Each ceiling difference is nonnegative when `r ≤ s`. The set is the image under `rootFunction`
  of the finite set of triples `(k, l, m)` with `k ≠ l` and
  `⌈r - c_{kl}(x)⌉ ≤ m < ⌈s - c_{kl}(x)⌉`. Injectivity follows from `eq_of_apply_eq_apply`.
  The proof counts the triples using `Finset.card_sigma` and `Int.card_Ico`.
- `rootValue_isInt_of_isSpecialPoint`: **special points.** If `x` is a special point
  (`AffineRootSystem.IsSpecialPoint`, KP Definition 1.3.39) then every `c_{kl}(x)`, `k ≠ l`, is
  an integer. The affine roots have nonzero derivative, so by
  `AffineRootSystem.isSpecialPoint_iff_ker` the derivative of `c_{kl} + 0` has the same kernel
  as that of an affine root `c_{k'l'} + m'` vanishing at `x`. Evaluating on translation vectors,
  `z_k - z_l` and `z_{k'} - z_{l'}` vanish for the same `z`, so `(k', l')` is `(k, l)` or
  `(l, k)`, and `c_{kl}(x) = ∓m'` (`rootValue_swap`).
