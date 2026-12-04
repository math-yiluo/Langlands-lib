# The group of a split chart over `ℚ_p`

Let `E` be a totally real field, `K` a totally complex quadratic extension
of `E`, `A` a central simple `K`-algebra with an involution `σ` of the second
kind, and `c : UnramifiedChart σ (rationalPrimePlace p) n` an unramified
chart above a rational prime `p`. The chart identifies `ℚ_p ⊗ A` with the
product `Π_{w | p} M_n(K_w)` over the places `w` of `K` above `p`
(`chartEquiv c.charts`), and in these coordinates the involution is
`θ(x)_w = J · c_w(x_{w̄})ᵀ · J` (`UnramifiedChart.involution_eq`), where `w̄`
is the conjugate place `placeConj w`. The group `G(ℚ_p)` of the chart is
`LocalPoints σ (rationalPrimePlace p)`, the similitudes `(g, μ)` with
`θ(g) g = μ`.

This module treats the case `IsSplitAbovePrime E K p`: every place of `E`
above `p` splits in `K` (`KottwitzSplitChartMatchingStatement.lean`). Then
the places of `K` above `p` fall into pairs `{w, w̄}` with `w ≠ w̄`, the
involution exchanges the factors of each pair, and a similitude is
determined by its components at one place of each pair together with its
multiplier. The module proves

  `G(ℚ_p) ≅ Π_{w upper} GL_n(K_w) × ℚ_p^×`,

and from it that at a regular semisimple element the stable class is one
conjugacy class. This is the standard description of a unitary similitude
group at a prime all of whose places in the totally real field split in the
CM field; the module derives it from the chart and
`AlgebraInvolution.CentralExchangeSplitting` and cites no source for it.

## Places

- `placeBelowSplit E w` is the place of `E` below a place `w` of `K` above
  `p`, the contraction of `w` to the integers of `E`.
- `placeConj_val_eq_conjPlace`: the conjugate place `placeConj w` of the
  chart frame is `Harris.conjPlace K w`, the place conjugate under the
  complex conjugation of the CM field.
- `placeConj_ne_of_isSplitAbovePrime`: under `IsSplitAbovePrime E K p`, no
  place of `K` above `p` is its own conjugate. The place `v` of `E` below
  `w` splits, and `FiniteUnitary.ne_conjPlace_of_isSplitPlace` says that
  then the places of `K` above `v` differ from their conjugates.
- `placeIndex K p` is a fixed numbering of the finitely many places above
  `p` (`Finite.equivFin`), and `IsUpperPlace E w` says that `w` is numbered
  before its conjugate. `isUpperPlace_placeConj_iff`: at a split prime, the
  conjugate of `w` is upper exactly when `w` is not. So the upper places
  contain exactly one place of each conjugate pair. The choice of numbering
  only fixes which place of each pair is used; nothing below depends on it.

## The product structure

- `UpperMatrices E K n p` is `Π_{w upper} M_n(K_w)`.
- `upperIndicator E` is the central idempotent of `Π_{w | p} M_n(K_w)`
  that is `1` at the upper places and `0` elsewhere; `upperExtend E`
  (extension by zero) and `upperRestrict E` (restriction, a ring
  homomorphism) relate the two products, with
  `upperRestrict_upperExtend`, `upperExtend_upperRestrict` (the composite
  the other way is multiplication by the indicator) and `upperExtend_mul`.
- `transportedInvolution_upperIndicator`: at a split prime the transported
  involution sends the indicator `e` to `1 - e`. At an upper place `w` the
  conjugate place is not upper, so `θ(e)_w = 0`; at a place that is not
  upper the conjugate is upper and `θ(e)_w = J · 1 · J = 1`, checked
  entrywise from `UnramifiedChart.involution_eq`.
- `chartSplitting c h` is the resulting
  `AlgebraInvolution.CentralExchangeSplitting` of the involution
  `σ.rationalInvolution.baseChange ℚ_p` with quotient `UpperMatrices`: the
  idempotent is the indicator pulled back by the chart, the projection is
  restriction to the upper places after the chart, and the section is
  extension by zero.
- `basePointsEquiv c h : LocalPoints σ (rationalPrimePlace p) ≃*
  (UpperMatrices E K n p)ˣ × ℚ_p^×` is
  `CentralExchangeSplitting.similitudesEquiv` of this splitting
  (`CentralExchangeSplitting.lean`): a similitude goes to its chart
  components at the upper places and its multiplier. `basePointsEquiv_fst_val`
  and `basePointsEquiv_snd` record the two components; both hold by
  definition. The units of `UpperMatrices` are the product of the groups
  `GL_n(K_w)` over the upper places.

## Stable conjugacy and characteristic polynomials

For a geometric chart `C : GeometricChart c θ` (the extension of the chart
to `Q̄_p ⊗ A ≅ Π_{i : K → ℂ} M_n(Q̄_p)`):

- `pointMatrices_baseGeometricPoints`: the geometric component of a point of
  `G(ℚ_p)` at an embedding `i` is its chart component at the place
  `harrisPlace p θ i`, mapped entrywise by `C.placeEmbedding i`
  (`GeometricChart.extendsChart`).
- `charpoly_pointMatrices_of_conj`: conjugation in the geometric group does
  not change the characteristic polynomials of the geometric components.
- `charpoly_chart_of_isStablyConjugate`: stably conjugate points of
  `G(ℚ_p)` have chart components with the same characteristic polynomial at
  every place above `p`. Every place is `harrisPlace p θ i` for some `i`
  (`KottwitzDual.harrisPlace_surjective`), and the characteristic polynomial
  over `K_w` is recovered from its image under the injective map
  `C.placeEmbedding i`.
- `separable_chart_of_isRegularSemisimple`: a regular semisimple point (every
  geometric component has separable characteristic polynomial,
  `IsRegularSemisimple`) has separable chart components at every place
  above `p`.
- `multiplier_eq_of_isStablyConjugate`: stably conjugate points have the
  same multiplier, since the multiplier group is commutative and
  `ℚ_p → Q̄_p` is injective.

## The stable class at a regular semisimple element

`stableClassIsConjugacyClassAt_of_split` proves
`StableClassIsConjugacyClassAt gamma`
(`KottwitzSplitChartRegularParts.lean`) for every regular semisimple
`gamma` of the group of a split chart: two points `x`, `x'` stably
conjugate to `gamma` are conjugate in `G(ℚ_p)`.

Proof. At each upper place `w`, the chart components `x_w` and `x'_w` have
the characteristic polynomial of `gamma_w`, which is separable. Over the
field `K_w`, two matrices with the same separable characteristic polynomial
are conjugate (`TraceFormula.exists_units_conj_of_charpoly_separable`,
applied to the local ring `K_w`): `x_w z_w = z_w x'_w` for some
`z_w ∈ GL_n(K_w)`. The point `g` of `G(ℚ_p)` with `basePointsEquiv g =
((z_w)_w, 1)` then satisfies `g⁻¹ x g = x'`: the two sides have the same
upper components `z_w⁻¹ x_w z_w = x'_w`, and the same multiplier, because
`x` and `x'` both have the multiplier of `gamma`. Since `basePointsEquiv`
is injective, the two points are equal. This is the conjugacy of regular
semisimple matrices with the same characteristic polynomial, applied in
each factor of the product.
