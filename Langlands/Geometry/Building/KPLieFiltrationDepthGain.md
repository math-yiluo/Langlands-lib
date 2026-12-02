# Trivial action on graded pieces from a uniform gain in depth

The predicate `LieFiltrationData.HasDepthGain L x g s` says that `X ↦ Ad(g) X - X`
carries every supplied lattice `𝔤_{x,t}`, `t ≥ 0`, into `𝔤_{x,t+s}`.

`adjoint_sub_mem_lieFiltrationReal` extends such a gain with `s ≤ 1` to the
real-depth lattices of `KPLieFiltrationDual`, under periodicity
`𝔤_{x,t+1} = 𝔪 𝔤_{x,t}` (`IsPeriodic`). For every real `r` it gives
`Ad(g) X - X ∈ 𝔤_{x,r+s}` when `X ∈ 𝔤_{x,r}`. The real lattices are defined
through the shift `n(r) = ⌈-r⌉₊`, and `n(r+s)` is either `n(r)` or `n(r) - 1`.
In the first case the gain applies directly to `a X` for `a ∈ 𝔪^{n(r)}`. In the
second case, for `b ∈ 𝔪^{n(r+s)}` and a uniformizer `ϖ`, the gain applied to
`(ϖ b) X ∈ 𝔤_{x,r+n(r)}` gives `ϖ (b (Ad(g) X - X)) ∈ 𝔤_{x,r+s+n(r+s)+1}`.
Periodicity and `mem_of_smul_mem_maximalIdeal_smul` cancel `ϖ`.

Two consequences hold when every element of a subgroup `N` has some gain
`0 < s ≤ 1`:

* `actsTriviallyOnGraded_of_hasDepthGain`: `N` acts trivially on
  `𝔤_{x,r}/𝔤_{x,r+}` for every real `r`, because `𝔤_{x,r+s} ⊆ 𝔤_{x,r+}`;
* `actsTriviallyOnDualGraded_of_hasDepthGain`: `N` acts trivially on
  `𝔤*_{x,r}/𝔤*_{x,r+}` for every real `r`.

For the dual statement, take `X ∈ 𝔤*_{x,r}` and `n ∈ N`, and let `s` be a gain
of `n⁻¹`. For `Y ∈ 𝔤_{x,t}` with `t > -(r+s)`,
`(Ad*(n) X - X)(Y) = X(Ad(n⁻¹) Y - Y)`. The argument lies in `𝔤_{x,t+s}` with
`t + s > -r`, so the value lies in `𝔪`. Hence `Ad*(n) X - X ∈ 𝔤*_{x,r+s}`, which
is contained in `𝔤*_{x,r+}`. This uses no left continuity of the filtration.

These are the graded statements of Kaletha–Prasad, *Bruhat–Tits Theory: A New
Approach* (2023), §13.3.1 and §13.3.4 (pp. 470–471), for supplied periodic
data.
