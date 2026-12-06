# Common signs of the simple Weyl conjugations on opposite roots

The module `Langlands.Covering.BrylinskiDeligne.IntegralKernelSigns` (namespace
`LocalSplitCover.IntegralKernel`) proves that conjugation by a simple Weyl word `w_{α_i}(1)`
acts on the root lines of `j` and `-j` with the same sign. This is the hypothesis `m_conj` of
`Langlands.Group.RootGroupBruhat.IntegralRootGroups` in the image of the full Steinberg group.
The field `k` is arbitrary.

## Results

* `trivVal`: the trivial additive valuation `k → WithTop ℝ` (`0` on nonzero elements);
  `normBound_trivVal_of_diagonal`: a diagonal matrix is `θ`-bounded for it and every `θ`.
* `eq_zero_of_x_diagonal` (**a nonzero root element is not diagonal**): if the root element
  `x_j(s)` of Chevalley data is a diagonal matrix, then `s = 0`. It is bounded for the trivial
  valuation and the height `θ = ℓ` (positive `j`) or `θ = -ℓ` (negative `j`), and
  `ChevalleyData.le_of_normBound_listProd` for the one-element list `[j]` gives
  `0 < θ(j) ≤ trivVal s`, so `s = 0`.
* `rankOneMat q M j`: the homomorphism `SL₂(k) → GL_r(k)` of the root `j` through the Chevalley
  model of dimension `r`. It sends the upper and lower unipotent matrices to the matrices of `x_j` and `x_{-j}`
  (`rankOneMat_upper`, `rankOneMat_lower`) and `diag(a, a⁻¹)` to a diagonal matrix
  (`rankOneMat_diag`, `rankOneMat_diag_offDiag`).
* `weylWord_conj_rootGenerator`: `w_j(1) x_j(u) w_j(1)⁻¹ = x_{-j}(-u)` in the full Steinberg
  group (relation (B′) at `a = 1`).
* `sign_eq_of_conj` (**common sign**): if conjugation by `w_{α_i}(1)` carries the matrices of
  `x_j(t)` and `x_{-j}(t)` to those of `x_{s_i j}(c t)` and `x_{-s_i j}(c' t)` with
  `c, c' = ±1`, then `c = c'`.

## Proof of `sign_eq_of_conj`

Suppose `c' = -c ≠ c`. Let `j' = s_i j` and `Z = U(c) L(c) U(c) ∈ SL₂(k)`, with `U` and `L` the
upper and lower unipotent matrices. Conjugating `w_j(1) = x_j(1) x_{-j}(-1) x_j(1)` by
`w_{α_i}(1)` gives the matrix `rankOneMat j' Z`. Conjugating the relation
`w_j(1) x_j(-1) w_j(1)⁻¹ = x_{-j}(1)` gives
`rankOneMat j' (Z U(-c)) = rankOneMat j' (L(-c) Z)`. In `SL₂(k)` one computes
`Z U(-c) = diag(-1, -1) U(4c) L(-c) Z`, so `rankOneMat j' (diag(-1, -1) U(4c))` is the identity,
and the matrix of `x_{j'}(4c)` is diagonal. Hence `4c = 0`, which is impossible when `c ≠ -c`
(the characteristic is then not two).

## Sources

* R. Steinberg, *Lectures on Chevalley groups*, AMS University Lecture Series 66 (2016),
  Chapter 3, Lemma 19 (a) and Lemma 20 (b), printed pp. 22–23 (PDF pp. 35–36): the sign
  `c(α, β)` of `ω_α x_β(t) ω_α⁻¹ = x_{w_α β}(c t)` satisfies `c(α, β) = c(α, -β)`; and
  Chapter 6, Lemma 37, printed p. 44 (PDF p. 57).
