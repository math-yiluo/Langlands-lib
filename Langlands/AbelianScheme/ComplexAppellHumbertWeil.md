# Finite Weil values of a line bundle with Appell–Humbert data

This module proves `ComplexAppellHumbertWeilStatement` as the theorem
`complexAppellHumbertWeil`, with the sign `σ = −1`. Let `A` be an abelian scheme
over `Spec ℂ` with exponential `u`, and let `L` be a line bundle on `A` with
Appell–Humbert data `(F, α, c)`: `c.IsAppellHumbert F α`, `E = F.realForm`, and
`H = appellHumbertHermitian E`. For periods `x, y` and `n > 0`, the finite Weil
pairing of `exp(x / n)` with `φ_L(exp(y / n))` is

`complexPolarizationWeilValue … x y = exp(−2πi / n) ^ F.integralForm x y`.

This is the formula of D. Mumford, *Abelian Varieties*, §24, Theorem 1 and the
computation after it (printed p. 237). The proof does not use that `L` is ample.

## Notation

Write `x' = x / n` and `y' = y / n`, so `n x' = x` and `n y' = y`. Write
`v = exp(y')`, `t = t_v` for the translation by `v` (`complexTranslation`), and
`m = [n]` for multiplication by `n`. Fix a line bundle `N` with the class of
`t^* L ⊗ L⁻¹` (`exists_translationDifference`), an isomorphism `Θ : t^* L ≅ N ⊗ L`,
and a trivialization `triv : m^* N ≅ 𝒪_A`
(`nonempty_multiplication_trivialization`).

## Scalars of fibre automorphisms and coordinate ratios

- `autValue θ ∈ ℂ` is the scalar by which an automorphism `θ` of the structure
  module of `Spec ℂ` acts. It is multiplicative (`autValue_trans`), equal to `1` on
  the identity and never zero. `autValue_pullback` computes it for the pullback of
  an automorphism along a complex point. `appLE_comp_ι_topIso` compares
  functions on an open subscheme with functions on the open.
- `ratioCoord`: let `q` and `qt = t(q)` be complex points, `ν` a frame of the fibre
  of `N` at `q`, and `Ψ₁`, `Ψ₂` frames of the fibres of `L` at `qt` and `q`
  (`frameCoord` is from `ComplexFibreCoordinate`). Through `Θ`, `ν` and the vector
  of `Ψ₂` give a vector of `(t^* L)_q = L_{qt}`. `ratioCoord … w ν Ψ₁ Ψ₂` is the
  coordinate of this vector at `w + y'` divided by the coordinate of the vector of
  `Ψ₂` at `w`. In Lean it is
  `frameCoord (w + y') qt Ψ₁ / (autValue (tensorFrameRatio Θ q ν Ψ₁ Ψ₂) · frameCoord w q Ψ₂)`.
  Its laws are:
  - it does not depend on `Ψ₁` and `Ψ₂` (`ratioCoord_trans_frames`,
    `ratioCoord_frames`);
  - replacing `ν` by `ν ≫ θ` divides it by `autValue θ` (`ratioCoord_trans_left`);
  - replacing `w` by `w + l` for a period `l` multiplies it by `exp(π H(y', l))`
    (`ratioCoord_add_period`). The two coordinates change by `e_l(w + y')` and
    `e_l(w)`, whose quotient is `exp(π H(y', l))` (`appellHumbertFactor_add`);
  - it is nonzero when `q = exp w` and `qt = exp(w + y')` (`ratioCoord_ne_zero`).

## The comparison function

`TranslationComparisonData u L` packages `n`, `y'` (`shift`), maps `mul` and
`trans` with `exp z ≫ mul = exp(n z)` and `exp w ≫ trans = exp(w + y')`, and `N`,
`Θ`, `triv`. `fibreFrame` chooses a frame of each fibre of `L`.

- `pointValue a q ha w` evaluates `triv` at a point `a` with `m(a) = q`
  (`evaluateFrame`), which gives a frame of the fibre of `N` at `q`. It returns the
  corresponding `ratioCoord` at `w`.
- `value z = pointValue (exp z) (exp(n z)) (n z)` is a function `ℂ^d → ℂ`.

Its properties:

1. `value_add_period`: `value(z + l) = value(z) · exp(π H(y', n l))` for a
   period `l`. The points `exp(z + l) = exp z` and `exp(n z + n l) = exp(n z)` do
   not change, and the shift of `w = n z` by the period `n l` is
   `ratioCoord_add_period`.
2. `value_ne_zero`: `value z ≠ 0`.
3. `differentiable_value`: `value` is entire. Near `z₀`, choose charts `C₁` of `L`
   around `t(m(exp z₀))` and `C₂` around `m(exp z₀)` (`exists_moduleChart`), and let
   `chartOpen` be the open of points `p` with `t(m(p)) ∈ C₁` and `m(p) ∈ C₂`. Over
   `chartOpen`, the trivialization `triv` and the two chart frames define the ratio
   automorphism `chartRatio` and its unit `chartFunction`. `value_eq_chart` shows
   that for `exp z ∈ chartOpen`,
   `value z = c.coord C₁.gen (n z + y') / (chartFunction(exp z) · c.coord C₂.gen (n z))`
   with nonzero denominator. It evaluates all frames at the point
   (`tensorFrameRatio_pullback`, `evaluateFrame_iterate`, `evaluateFrame_compIso`)
   and uses `frameCoord_evaluateFrame`. The coordinates and
   `z ↦ complexLocalValue (exp z)` are complex analytic. `exp z` stays in
   `chartOpen` for `z` near `z₀`, because the value of the constant function `1` on
   `chartOpen` is continuous and vanishes off it. So `value` is differentiable at
   `z₀`.
4. `value_eq_mul_exp`: if `n y' = y` for a period `y`, then
   `value z = value 0 · exp(π H(z, y))`. Indeed `H(y', n l) = H(y, l)` by the
   homogeneity of `H`. Let `G(z) = value z · exp(−π H(z, y))`. Then
   `G(z + l) = G(z) · exp(π (H(y, l) − H(l, y)))` by complex linearity of `H` in its
   first argument. Also `H(y, l) − H(l, y) = 2i E(y, l)`
   (`appellHumbertHermitian_sub_swap`), and `E(y, l)` is an integer
   (`F.integral_agreement`), so `G` is periodic. `G` is entire, so it is constant by
   `eq_of_differentiable_of_periodic`, which applies because the period lattice is
   discrete and of full rank (`u.discrete`, `u.full`).
5. `value_mul_autValue`: for a period `x` and `x'` with `n x' = x`, the points
   `exp 0` and `exp x'` both map to the origin under `m`. Let
   `W = equalCompositeUnitAut m (exp 0) (exp x') h triv`. Then
   `value x' · autValue W = value 0 · exp(π H(y', x))`. By
   `equalCompositeUnitAut_eq_evaluateFrames`, the evaluation of `triv` at `exp x'` is
   its evaluation at `exp 0` followed by `W`. Both values are `pointValue`s over
   `q = exp 0`, at `w = x = 0 + x` and `w = 0`. So the claim follows from
   `ratioCoord_trans_left` and `ratioCoord_add_period`.

## The main theorem

`complexAppellHumbertWeil` takes `σ = −1`. Given the data, it chooses `x'`, `y'`
with `exp(x') = exp(x / n)` and `exp(y') = exp(y / n)` (`u.periodTorsionMap`), and
`N`, `Θ`, `triv` as above. It also chooses the isomorphism `e` of
`nonempty_dualPointFamily_iso`. The points are identified by
`exp_comp_multiplication` (`exp z ≫ [n] = exp(n z)`) and
`exp_comp_complexTranslation` (`exp w ≫ t_{exp y'} = exp(w + y')`).

1. `levelWeil_eq_unitAut` identifies the Weil value with the scalar of
   `equalCompositeUnitAut [n] 0 (exp(x / n)) triv`. Since the origin is `exp 0`,
   `equalCompositeUnitAut_congr` turns this into `autValue W` with `W` as in
   property 5.
2. Properties 4 and 5 give `value 0 · exp(π H(x', y)) · autValue W = value 0 · exp(π H(y', x))`,
   and `value 0 ≠ 0`. Hence `autValue W = exp(π H(y', x) − π H(x', y))`.
3. By homogeneity, `H(y', x) = H(y, x')` and
   `n (H(y, x') − H(x', y)) = H(y, x) − H(x, y) = 2i E(y, x) = −2i E(x, y)`. So
   `π H(y', x) − π H(x', y) = −2πi E(x, y) / n`. Since `E(x, y)` is the integer
   `F.integralForm x y`, the value is `exp(−2πi / n) ^ F.integralForm x y`
   (`Complex.exp_int_mul`).

## Sources

D. Mumford, *Abelian Varieties* (Tata Institute of Fundamental Research Studies
in Mathematics 5, Oxford University Press, 1970), literature ID
`mumford-abelian-varieties-full-scan`. In this scan, PDF page `p` shows the
printed pages `2p − 10` and `2p − 9`.

- §24, Theorem 1, printed p. 237 (PDF p. 123): for `L = L(H, α)` on `V / U`,
  `E = Im H`, and `x, y ∈ U^⊥`, the commutator pairing of the theta group is
  `e^L(π x, π y) = e^{−2πi E(x, y)}`. The computation after the theorem combines
  it with §23, property (5), to get
  `ē_{l^k}(π(u / l^k), φ_L π(v / l^k)) = (e^{2πi / l^k})^{−E(u, v)}` for periods
  `u, v`. The theorem here gives the same sign, `σ = −1`, for the Library's
  pairing `finiteWeilLevelBilinearMap` and every `n > 0`.
- §2, printed pp. 19–20 (PDF pp. 14–15): the Hermitian form `H` with `Im H = E`
  and the factor of automorphy `e_l(z)`.

Mumford obtains Theorem 1 from the automorphisms `ψ_{σ, v}` of `ℂ × V` that
descend to `L(H, α)`. The Lean proof takes another route to the same exponent. It
computes the Library's Weil pairing at complex points from the algebraic fibres of
`L` and the coordinates of `ExponentialCoordinate`. The factor of automorphy enters
through `frameCoord_add_period`, and Liouville's theorem replaces an explicit
isomorphism `t_v^* L ≅ N ⊗ L`.
