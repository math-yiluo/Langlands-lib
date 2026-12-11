# Symbol quotients and finite generation over a subalgebra

Let `L` be a Lie algebra over a field `k`, let `ρ : U(L) → End_k(V)` be a representation of its
enveloping algebra and let `W ⊆ V` be a subspace, with filtration `F_n = U_n(L) W`
(`moduleFiltration`, module `EnvelopingModuleFiltration`). The symmetric algebra `S(L)` acts on
the associated graded module `gr V = ⊕_n F_n / F_{n-1}` through `moduleSymmetricAction` (module
`EnvelopingModuleSymbolAction`). This module gives the graded criterion for finite generation
over the enveloping algebra of a subalgebra `N ⊆ L`: if `gr V` modulo the symbols of `N` is
finite-dimensional, then `V` is finitely generated over `U(N)`. It is the linear-algebra core of
Osborne's finite generation theorem (N. R. Wallach, *Real Reductive Groups I*, Academic Press,
1988, §3.7, Corollary 3.7.2, printed p. 96), where `N` is the complexified nilradical of a
minimal parabolic subalgebra; the argument here works with the associated graded module instead
of Wallach's finite-dimensional subspace `E` of `U(𝔤_ℂ)` (Proposition 3.7.1).

## Central elements

- `central_mem_moduleFiltration`: a central element `z` of `U(L)` that maps `W` into `W` maps
  every `F_n` into itself, since `z a w = a z w` for `a ∈ U_n(L)`, `w ∈ W`.
- `moduleSymmetricAction_trace_pow_eq_zero_of_mem`: for a `d × d` matrix `A` with entries in
  `L` and `m ≥ 1`, if the trace `tr(A^m)` computed in `U(L)` maps every `F_n` into itself, then
  the trace `tr(A_S^m)` computed in `S(L)` acts by zero on `gr V`. By
  `moduleSymmetricAction_matrix_pow` (module `EnvelopingModuleSymbolVanishing`) it acts by the
  shift of degree `m` induced by `tr(A^m)`, which maps `F_n` into `F_n ⊆ F_{n+m-1}`. This
  generalizes `moduleSymmetricAction_trace_pow_eq_zero`, where `tr(A^m)` acts by a scalar; with
  `central_mem_moduleFiltration` it applies to central traces when `W` is stable under the
  center.

## The quotient by the symbols of a subspace

For a subspace `N ⊆ L`:

- `symbolSpan N` is the span of the vectors `ŷ · g` with `y ∈ N` and `g ∈ gr V`, where `ŷ` is
  the degree-one symbol of `y`; `moduleSymmetricAction_mem_symbolSpan` shows it is stable under
  `S(L)`, as `S(L)` is commutative.
- `symbolLevel N j` is the subspace `F_{j-1} + span{y u : y ∈ N, u ∈ F_{j-1}}` of `V`, and
  `symbolComponent N j` is the `j`-th component of `gr V` followed by the quotient of `F_j` by
  `symbolLevel N j`. Its values on the summands are `symbolComponent_of_self` and
  `symbolComponent_of_ne`, and `symbolComponent_eq_zero` shows that it vanishes on
  `symbolSpan N`: the vector `ŷ · [u]`, `u ∈ F_i`, is the class of `y u` in degree `i + 1`, and
  `y u ∈ symbolLevel N (i + 1)`.

`exists_moduleFiltration_succ_le` is the eventual generation step. Let `q : gr V → Q` be a
linear map to a finite-dimensional space whose kernel lies in `symbolSpan N`, for instance the
quotient map by `symbolSpan N` when that quotient is finite-dimensional. Then there is `d` such
that `F_{m+1} ⊆ F_m + span{y u : y ∈ N, u ∈ F_m}` for every `m ≥ d`. Proof: for every degree
`j` with `F_j ⊄ symbolLevel N j` choose `v_j ∈ F_j` outside `symbolLevel N j`. The images
`q([v_j])` are linearly independent: a vanishing linear combination puts `Σ c_j [v_j]` in
`symbolSpan N`, and applying `symbolComponent N j` gives `c_j [v_j] = 0` modulo
`symbolLevel N j`, so `c_j = 0`. As `Q` is finite-dimensional, these degrees form a finite set,
and any bound `d` of it works.

## Finite generation

`finite_of_moduleFiltration_succ_le`: let `L` be finite-dimensional, `π : L → End_k(V)` a Lie
algebra representation and `N ⊆ L` a Lie subalgebra, and let `W` be finite-dimensional and
generate `V` over `U(L)` (acting through the lift of `π`). If
`F_{m+1} ⊆ F_m + span{y u : y ∈ N, u ∈ F_m}` for all `m ≥ d`, then `V` is finitely generated
over `U(N)`, acting through the lift of the restriction of `π` to `N`. The piece `F_d` is
finite-dimensional (as `U_d(L)` is, `degreeFiltration_finite`), so a finite spanning set of it
generates a `U(N)`-submodule `M`; by induction on `m`, `F_m ⊆ M` for every `m`, and the union
of the `F_m` is `V` (`exists_mem_moduleFiltration`).
