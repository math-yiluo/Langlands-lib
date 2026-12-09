# Closures of `(𝔤_ℂ, K)`-submodules of the Harish-Chandra module are `G`-invariant

Module: `Langlands.Representation.RealReductive.HarishChandraClosure`.

Let `R : RealReductiveGroup 𝔸 G` be a linear real reductive group with maximal compact
subgroup `K`, `π` a Fréchet representation of `G` admissible for `K`, and `(ρ, dπ)` a
Harish-Chandra module of `π` (`IsHarishChandraModuleOf`), with `ι` the inclusion of the
Harish-Chandra space into `π.Space`. The main result is

`topologicalClosure_map_invariant`: for every subspace `U` of the Harish-Chandra space that is
stable under every `ρ k` and every `dπ X`, the closure of `ι U` in `π.Space` is
`G`-invariant.

This is Knapp, *Representation Theory of Semisimple Groups* (1986), Theorem 8.9, printed
p. 212: the closure of a `𝔤`-invariant subspace of `K`-finite vectors is `G`-invariant. Knapp
proves it for a linear connected reductive group and an admissible representation on a Hilbert
space. He shows that `g ↦ (π(g) u, v)`, for `u` in the subspace and `v` orthogonal to it, is
real analytic on `G` (Theorem 8.7) and vanishes near `1`, hence everywhere because `G` is
connected. Here `G` need not be connected and `V` is only Fréchet: continuous linear
functionals replace orthogonal complements, analyticity is used along one-parameter subgroups,
and the Cartan decomposition `G = K exp(𝔭)` reduces `G`-invariance to `K`-stability and
one-parameter subgroups.

## Statements and proofs

- `hasDerivAt_matrixCoeff_exp`: for a vector `v` of the Harish-Chandra space, the derivative
  of `t ↦ F(π(exp tX) v)` is `t ↦ F(π(exp tX) dπ(1 ⊗ X) v)`. The difference quotient at `t` is
  the image under the continuous map `F ∘ π(exp tX)` of the difference quotient defining
  `dπ(1 ⊗ X) v` (`hasLieDerivativeFrechet_dπ`), by `exp((t + s)X) = exp(tX) exp(sX)`.
- `matrixCoeff_exp_eq_zero`: if `U` is `dπ`-stable and the continuous linear functional `F`
  vanishes on `ι U`, then `F(π(exp tX) u) = 0` for `u ∈ U` and all real `t`. Write
  `φ(t) = F(π(exp tX) u)`. Its `n`-th derivative is `t ↦ F(π(exp tX) dπ(1 ⊗ X)ⁿ u)`, which
  vanishes at `0` because `dπ(1 ⊗ X)ⁿ u ∈ U`. `φ` is real analytic at every point: at `t₀`
  it is the function of `analyticAt_matrixCoeff_exp` (for the functional `F ∘ π(exp t₀X)`)
  shifted by `t₀`. So `φ` has infinite order of vanishing at `0`
  (`natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero`), and an analytic function on the
  connected line with a zero of infinite order is zero
  (`AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero`).
- `topologicalClosure_map_invariant`: write `g = k exp(X)` with `k ∈ K`, `X ∈ 𝔭`
  (surjectivity of `cartanMap`, from `cartanDecomposition`). By
  `Langlands.Analysis.mem_topologicalClosure_of_forall_complex_annihilator` it suffices that
  every continuous linear functional `ℓ` vanishing on `ι U` vanishes at `π(g) w` for `w` in the
  closure. The functional `ℓ' = ℓ ∘ π(k)` vanishes on `ι U`, as `π(k) ι x = ι (ρ k x)` and
  `U` is `ρ`-stable. By `matrixCoeff_exp_eq_zero` (at `t = 1`) the functional
  `ℓ' ∘ π(exp X)` vanishes on `ι U`, hence on its closure, which contains `w`; and
  `ℓ(π(g) w) = ℓ'(π(exp X) w)`.
