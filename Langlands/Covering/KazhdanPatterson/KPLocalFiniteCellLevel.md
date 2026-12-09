# Cell levels of the Kazhdan–Patterson local covers at the finite places

The module `Langlands.Covering.KazhdanPatterson.KPLocalFiniteCellLevel` applies
`exists_isKPCellFactorization` (`KPLocalCellLevel`) to the local covers `E_v` of `GL_r(K_v)` at
the finite places `v` of a number field `K`, for a restricted product cocycle `D` over the tame
levels. The proof of Lemma I.3.1 of Kazhdan and Patterson (*Metaplectic forms*, Publ. Math.
IHÉS 59 (1984), printed p. 75) uses sections built from the characteristic function of a small
open compact subgroup; the subgroups produced here are those subgroups for the local factors at
the finite places of `S` in the place-set form of the lemma (§II.2, pp. 118–119). All declarations are in the namespace `Langlands.KazhdanPatterson`.

- `exists_norm_ne_one_adicAbvCompletion` (theorem): the completion of `K` at a finite place `v`
  has a nonzero element of norm different from `1`, namely a nonzero element of the prime `v` of
  the ring of integers, whose `v`-adic absolute value is `< 1`. So the completion is a nontrivially
  normed field; it is complete and its norm is ultrametric.
- `exists_isKPCellFactorization_inl` (theorem): **cell levels at a finite place.** Let `E_v`
  carry a group topology for which the projection `q_v` is a local homeomorphism, let `H` satisfy
  `IsKPLocalMaximalAbelian D v H`, let `w ∈ E_v` with `q_v(w) l q_v(w)⁻¹` upper unitriangular for
  every lower unitriangular `l`, and let `μ` be a continuous character of `H`. Then every
  neighbourhood `W` of the identity of `E_v` contains an open subgroup `K'` with
  `IsKPCellFactorization H Ñ_v (w⁻¹ Ñ_v w) K'` (`Ñ_v` the canonical lift of the upper
  unitriangular group, `kpLocalLiftedUnipotent`): every element of `K'` is a product `h u l` with
  `h ∈ H ∩ K'`, `u ∈ Ñ_v` and `l ∈ w⁻¹ Ñ_v w ∩ K'`, an inclusion
  `K' ⊆ (H ∩ K') Ñ_v (w⁻¹ Ñ_v w ∩ K')`; moreover the character `μ` is trivial on the elements of
  `K'` that lie in `H`.

  The integer `n` is nonzero in `K_v`, which has characteristic zero. The subgroup comes from
  `exists_isKPCellFactorization` applied inside `W ∩ μ⁻¹(B)`, where `B` is the set of `z ∈ ℂˣ`
  with `‖z - 1‖ < 1/2` (a neighbourhood read through the subspace topology of `H`). The hypothesis
  of that theorem on the torus is supplied by `IsKPLocalMaximalAbelian.mem_of_projection_eq_pow`:
  every element of `E_v` over the `n`-th power of a diagonal matrix (so every element of the torus
  preimage `H̃_v` over such a matrix) lies in `H`. For `h ∈ H ∩ K'` all powers `h^k` lie in
  `K'`, so `‖μ(h)^k - 1‖ < 1/2` for every `k`, which forces `μ(h) = 1`
  (`complex_eq_one_of_forall_norm_pow_sub_one_lt`).
