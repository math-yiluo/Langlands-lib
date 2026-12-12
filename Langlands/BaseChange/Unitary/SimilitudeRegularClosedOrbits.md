# Closed regular (twisted) conjugacy classes of unramified unitary similitudes

This module shows that regular semisimple conjugacy classes in a similitude group are closed.
For an unramified similitude datum `D`, it shows the same for twisted conjugacy classes of
elements of the upper similitude group whose ordered norm is regular semisimple.

## A closedness criterion

`isClosed_range_twistedConj_of_locally θ δ hΨ hδ hloc`: let `θ` be an endomorphism of a
topological group `G`, `Ψ` a closed set containing the twisted class
`{x⁻¹ δ θ(x)}` of `δ`, and suppose every `ε ∈ Ψ` has a neighbourhood in `Ψ` contained in
the twisted class of `ε`. Then the twisted class of `δ` is closed. A point `ε` of the closure
lies in `Ψ`. Its neighbourhood in `Ψ` meets the class of `δ`, so `ε` is twisted conjugate to
an element of that class.

`coe_prod_range_of_comm`: in a commutative subgroup, the value of `∏_{i<m} f(i)` is the ordered
product of the values. It translates norms computed in a commutative centralizer into the
ambient group.

## Ordinary conjugacy classes

For `C : SimilitudeModel S n` over a Hausdorff topological ring and a regular semisimple `y`,
`isClosed_range_conj` states that the conjugacy class of `y` is closed. The class lies in the
closed set `charpolyFibre y` (`conj_mem_charpolyFibre`, with
`UnramifiedUnitaryDatum.charpoly_conj_component` for the component characteristic
polynomials). Every `ε` in this fibre is regular semisimple
(`isRegularSemisimple_of_mem_charpolyFibre`) and has the same fibre (`charpolyFibre_eq`). By the
local conjugacy theorem `SimilitudeModel.eventually_exists_conj_eq`, a neighbourhood of `ε` in the
fibre lies in the class of `ε`.

## The cyclic action and the ordered norm

For `D : UnramifiedSimilitudeDatum F n` over a characteristic-zero nonarchimedean local field:

- `continuous_matrixAction`, `continuous_ambientAction`, `continuous_action`,
  `continuous_action_pow`: the cyclic generator acts continuously on matrices, on their units
  and on the upper similitude group `D.upper.G`. The last case follows through the closed
  embedding `matrixUnit`, using `action_matrixUnit`. The coefficient action is continuous by
  `D.continuous_coefficientAction`.
- `continuous_norm`: the ordered norm `N(δ) = δ θ(δ) ⋯ θ^{d-1}(δ)` is continuous.
- `hasSmallRoots_units`: the units of the multiplier algebra `D.extension.L`, a finite product
  of local fields, have small `d`-th roots for `d ≠ 0`.
- `action_norm`: `θ(N(ε)) = ε⁻¹ N(ε) ε`, since `θ^d = 1`. `orderedNorm_succ'` is the recursion
  `N_{m+1}(x) = x θ(N_m(x))`, and `norm_twistedConj_action` states
  `N(x⁻¹ δ θ(x)) = x⁻¹ N(δ) x`.
- `normCentralizerAction ε`: the endomorphism `g ↦ ε θ(g) ε⁻¹` of the centralizer `T` of
  `ν = N(ε)`. It preserves `T` by `action_norm`, it is continuous, and its iterates are
  described by `normCentralizerAction_iterate`.
- `orderedNorm_mul_eq`: for `s ∈ T`, `N_m(s ε) = (∏_{i<m} τ^i(s)) N_m(ε)` with `τ` this
  endomorphism and the product taken in order in `D.upper.G`.

## Twisted conjugacy classes

`eventually_exists_twistedConj_eq hν`: suppose `ν = N(ε)` is regular semisimple. Then every
`ε'` close to `ε` whose norm lies in `charpolyFibre ν` is twisted conjugate to `ε`. Proof:

1. `T` is commutative (`SimilitudeModel.centralizerCommGroup`) and has small `d`-th roots
   (`SimilitudeModel.hasSmallRoots_centralizer` with `hasSmallRoots_units`). By
   `Langlands.LocalField.HasSmallRoots.eventually_exists_coboundary`, every `s ∈ T` close to
   `1` with `∏_{i<d} τ^i(s) = 1` is a coboundary `τ(c) c⁻¹`.
2. The map `(k, ε') ↦ k⁻¹ ε' θ(k) ε⁻¹` is continuous and sends `(1, ε)` to `1`. Choose
   neighbourhoods `U₀` of `1` and `V` of `ε` whose product it maps into the neighbourhood of
   step 1.
3. Since the norm is continuous, `N(ε')` is close to `ν` and lies in `charpolyFibre ν`. Local
   conjugacy gives `k ∈ U₀` with `k ν k⁻¹ = N(ε')`. Then `ε'' = k⁻¹ ε' θ(k)` has norm `ν`.
4. Applying `action_norm` to `ε''` and to `ε` shows that `s = ε'' ε⁻¹` commutes with `ν`, so
   `s ∈ T`. By `orderedNorm_mul_eq`, `ν = N(s ε) = (∏_{i<d} τ^i(s)) ν`, so the norm of `s`
   along `τ` is `1`.
5. Hence `s = τ(c) c⁻¹ = c⁻¹ τ(c)` for some `c ∈ T`. Since `T` is commutative this means
   `ε'' = c⁻¹ ε θ(c)`, and `ε'` is the twisted conjugate of `ε` by `c k⁻¹`.

`isClosed_range_twistedConj hδ`: if `N(δ)` is regular semisimple, the twisted class of `δ` is
closed. Take `Ψ = N⁻¹(charpolyFibre N(δ))`, which is closed by continuity of the norm. It
contains the twisted class by `norm_twistedConj_action`. Every `ε ∈ Ψ` has regular semisimple
norm with the same fibre, so the criterion applies with `eventually_exists_twistedConj_eq`.

## Sources

- Kottwitz, *Harmonic Analysis on Reductive p-adic Groups and Lie Algebras*, in Arthur,
  Ellwood and Kottwitz (eds.), *Harmonic Analysis, the Trace Formula, and Shimura Varieties*,
  Clay Mathematics Proceedings 4 (2005), §3.2, printed pp. 406–407. Each `G(F)`-orbit is open
  and closed in the `F`-points of its geometric class. When `γ` is semisimple that class is
  closed, so the `G(F)`-orbits are closed in `G(F)`.
- Arthur and Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
  Formula*, Annals of Mathematics Studies 120 (1989), Chapter 1. §1, printed p. 3, Lemma 1.1,
  covers the norm map and the relation between `σ`-conjugacy and conjugacy of norms. §3,
  printed p. 22, states that the `σ`-conjugacy orbit of a `σ`-semisimple element is closed.
  The twisted statement here covers elements whose ordered norm is regular semisimple. Its
  proof is the local argument above, not the reduction to the non-connected group used there.
