# A highest weight vector of weight `ρ` in the spin module of `GL_n(ℂ)`

Module: `Langlands.Representation.RealReductive.SpinHighestWeight`, namespace
`Langlands.RealReductive.DiracGL`.

## Contents

* `exists_common_kernel`: a finite family of pairwise anticommuting matrices
  (`T_i T_j + T_j T_i = 0`, so `T_i² = 0`) has a common nonzero kernel vector. Induction on the
  family: if `s` is a common kernel vector of the others and `T_k s ≠ 0`, then `T_k s` is
  killed by `T_k` (`T_k² = 0`) and by the others (anticommutation).
* `cU p q = cliffC (E_pq)`; `cU_anticomm` (`c(E_pq) c(E_rt) + c(E_rt) c(E_pq) = -2δ_qr δ_pt`),
  so the `c(E_pq)` with `p < q` anticommute pairwise and `exists_spin_lowest` gives `s ≠ 0`
  with `c(E_pq) s = 0` for all `p < q`.
* `sum_frame_bilin`: for a complex bilinear `Φ`, `∑_a Φ(x_a, x_a) = ∑_{p,q} Φ(E_pq, E_qp)`
  (from `complex_expansion_p` with `Z = E_ji`). Applied to the bilinear map `spinBilin`, it
  gives `spinC_eq_units`: `σ(Z) = -¼ ∑_{p,q} c([Z, E_pq]) c(E_qp)`.
* With `cliffC_lie_units` (`c([E_ab, E_cd]) = δ_bc c(E_ad) - δ_da c(E_cb)`), for a common kernel
  vector `s` of the `c(E_pq)`, `p < q`:
  `spinC_upper`: `σ(E_rt) s = 0` for `r < t`;
  `spinC_diag`: `σ(E_rr) s = ((n - 1)/2 - r) s`, using `pair_lt` (`c(E_pq) c(E_qp) s = -2 s` for
  `p < q`), `pair_gt` (`= 0` for `p > q`) and the counts `#{q > r} = n - 1 - r`,
  `#{q < r} = r` (`card_Ioi_cast`, `card_Iio_cast`).

So `s` is a highest weight vector of weight `ρ_p = (n - 1)/2 - p` for `σ`, for the upper
triangular Borel subalgebra.
