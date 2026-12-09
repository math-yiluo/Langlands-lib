# Smooth local cell factors at the infinite places

The module `Langlands.Covering.KazhdanPatterson.KPArchimedeanPlaceSmooth` applies the smoothness
of cell vectors (`KPArchimedeanCell`) to the local covers `E_w` of `GL_r(K_w)` at the infinite
places `w` of a number field `K`, for a restricted product cocycle `D` over the tame levels. The
completion `K_w` is `ℝ` or `ℂ` (the Library's `RCLike` structure on the completions,
`Langlands.Global.InfiniteCompletionRCLike`). The proof of Lemma I.3.1 of Kazhdan and Patterson
(*Metaplectic forms*, Publ. Math. IHÉS 59 (1984), printed p. 75) uses a small open compact subgroup
of a non-archimedean cover; the smooth bump factors here are the archimedean adaptation of that
construction, needed for the adelic separating sections at the infinite places of `S` in the
place-set form of the lemma (§II.2, pp. 118–119). Smoothness on `GL_r(K_∞)` is membership
in `ArchimedeanGL.smoothFunctions K r`. All declarations are in the namespace
`Langlands.KazhdanPatterson`.

## Smooth functions on `GL_r(K_∞)`

- `mem_smoothFunctions_of_contDiff_map` (theorem): for a continuous ring homomorphism
  `ev : K_∞ → F` to `ℝ` or `ℂ` and a smooth `k` on `r × r` matrices over `F`, the function
  `x ↦ k(ev(x))` on `GL_r(K_∞)` is smooth.
- `prod_mem_archimedeanSmoothFunctions` (theorem): finite products of smooth functions on
  `GL_r(K_∞)` are smooth.

## Components at the places

- `kpInfiniteAdeleEval w`: the ring homomorphism `K_∞ → K_w` taking the `w`-component; it is
  continuous (`continuous_kpInfiniteAdeleEval`).
- `kpAdeleEval_inl_eq_of_snd_eq` (theorem): the component of an adele at a finite place depends
  only on its finite part.
- `kpAdelicGLEval_ofInfinite_inl`, `kpAdelicGLEval_ofInfinite_inr` (theorems): for
  `x ∈ GL_r(K_∞)` viewed in `GL_r(𝔸_K)` (`AdelicGL.ofInfinite`), the component at a finite place
  is `1` and the component at an infinite place `w` is the `w`-component of `x`.

## The local factors

- `exists_smooth_kpLocalCellFactor_inr` (theorem): **smooth local cell factors at an infinite
  place.** Let `E_w` carry a group topology for which `q_w` is a local homeomorphism, let
  `H ≤ H̃_w` satisfy `IsKPLocalMaximalAbelian`, let `q_w(w₀) l q_w(w₀)⁻¹` be upper
  unitriangular for every lower unitriangular `l` and `q_w(w₀)⁻¹ u q_w(w₀)` lower unitriangular for
  every upper unitriangular `u`, and let `μ` be a continuous character of `H`. Then every
  neighbourhood `W` of the identity matrix contains the support of a continuous `b ≥ 0` with
  `b(1) = 1` such that, for the local cell factor
  `Φ = kpLocalCellFactor D w hA H w₀ e μ (b ∘ q_w)` and all `e`, `g`, there is a smooth function
  `h` on `GL_r(K_∞)` with `Φ(g y) = h(x)` for all `y` near `1` and all `x ∈ GL_r(K_∞)` whose
  `w`-component is `q_w(y)`.

  The function `b` is a smooth bump function (`ContDiffBump`) centred at `1` with support in a
  ball inside `W`. The hypotheses of `exists_contDiff_cellFactor_slice` hold for the canonical lift
  of the upper unitriangular group: the kernel of `q_w` is central and killed by `n`, and an
  element `x` over a diagonal matrix `diag(d)` has `x^(2n)` over `diag((d^2)^n)`, hence in `H`
  (`IsKPLocalMaximalAbelian.mem_of_projection_eq_pow`). That theorem gives a smooth `k` on matrices
  with `Φ(g y) = k(q_w(y))` near `1`, and `h = k ∘ kpInfiniteAdeleEval w` is smooth by
  `mem_smoothFunctions_of_contDiff_map`.
