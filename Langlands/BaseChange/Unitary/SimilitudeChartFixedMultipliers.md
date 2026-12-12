# Fixed and unit multipliers of the chart products

The module `Langlands.BaseChange.Unitary.SimilitudeChartFixedMultipliers` proves the
multiplier identities in `ChartQuotientMeasureComparison` for a `SimilitudeChartDatum D`. These
are the identities that do not involve measures. They describe the multipliers of the
conjugators that keep a twisted chart point on the chart, the fixed central points of the
hyperspecial level, and the support of a spherical extension along twisted conjugates.

In Kottwitz 1986 §4 (pp. 249–250) and Clozel 1990 §6.1 (printed pp. 282–285), the base change
of the similitude groups with constrained multiplier is compared with the base change of the
full product groups. That comparison uses these identities: Hilbert's Theorem 90 for the cyclic
scalar algebra, the parity of multiplier orders in the unramified quadratic case, and the fact
that a unit multiplier fixed by the cyclic action comes from a central point of the level. The
Lean proofs below follow this route. The fine points about the étale algebra `L` (a finite
product of unramified fields `B j`) are proved coordinatewise.

## Local fields

- `localFieldData_ord_zpow`: the normalized order of `a ^ z` is `z * ord a`.
- `valuation_ringHom_eq_one g hx`: a ring homomorphism `g` of nonarchimedean local fields maps
  elements of valuation one to elements of valuation one. Such elements are those whose powers
  and inverse powers stay compact, and `g` is continuous
  (`LocalFieldRingHom.continuous_ringHom`).
- `valuation_eq_one_of_ringHom g hx`: the converse. If `g x` has valuation one, then so has `x`.
  Apply `LocalFieldRingHom.valuation_le_one_of_map` to `x` and to `x⁻¹`.

## Units of the étale algebra

These results are stated for `E : UnramifiedEtaleCoordinates F`, with component fields `E.B j`
and normalized orders `(E.localData j).ord`.

- `unitsOrdZero` (definition): the subgroup of units of order zero in every component, i.e.
  `HasConstantOrd x 0`.
- `ordHom j` (definition): the order at the component `j`, as a homomorphism to
  `Multiplicative ℤ`.
- `powUnitsHom ϖ` (definition): the homomorphism `Multiplicative (E.I → ℤ) →* E.Lˣ` sending
  `v` to the unit with coordinate `ϖ ^ v j` at `j`. If `ϖ` has order one,
  `ord_powUnitsHom` says that the orders of `powUnitsHom ϖ v` are `v`.
  `inv_powUnitsHom_mul_mem` says that dividing `x` by `powUnitsHom ϖ (ord x)` gives a unit of
  order zero.
- `map_pow_div_mem_unitsOrdZero`: if `σ x / x` has order zero, then so has `σ^k x / x` for
  every `k`.
- `natCast_mul_ord_eq hσ x hx j`: let `σ` generate a cyclic algebra of degree `l`
  (`IsCyclicAlgebra σ l`) and let `σ x / x` have order zero. Then `l * ord_j x` is the order of
  the norm of `x`, at every component `j`. The product `∏_{k < l} σ^k x` is the norm. It equals
  `x ^ l` times the product of the quotients `σ^k x / x`, which have order zero.
- `exists_div_algebraMap_mem_unitsOrdZero hσ x hx`: under the same hypotheses, `x` is a base
  scalar times a unit of order zero. By the previous item, `x` has the same order `k` in every
  component. Divide by a scalar of order `k`.
- `ord_norm_eq_zero hσ u hu`: the norm of a unit of order zero has order zero.
- `exists_equiv_apply σ`: an algebra automorphism `σ` of `L` permutes the components. There are a
  permutation `π` and ring maps `g j : B (π j) → B j` over `F` with `σ x j = g j (x (π j))`.
  Each coordinate of `σ` is a ring map from `L` to a field, so it factors through one component
  (`LocalFieldRingHom.exists_eq_comp_eval`). The resulting map `π` is surjective because `σ` is
  injective on the primitive idempotents, and a surjection of a finite set is a bijection.
- `eq_empty_or_eq_univ hσ π g hg S hS`: if `σ` generates a cyclic algebra, then a set of
  components invariant under `π` is empty or everything. The indicator idempotent of such a set
  is fixed by `σ`, hence a base scalar, hence `0` or `1`.
- `map_powUnitsHom`, `ord_map_apply`: `σ` permutes the coordinates of `powUnitsHom ϖ v` and the
  orders of every unit by `π`.

## The relative similitude data

- `SimilitudeModel.sq_mem_range_multiplier`: every square is a multiplier. It is the norm of a
  scalar.
- `UnramifiedSimilitudeDatum.action_scalarPoint_of_fixed`: the scalar point with a fixed
  coefficient and a fixed multiplier is fixed by the cyclic action.
- `UnramifiedSimilitudeDatum.exists_fixed_central R t ht hσ`: let the extension multiplier `t`
  have order zero and be fixed by the generator. Then `t` is the multiplier of a point `z` of the
  hyperspecial level that is central and fixed by the cyclic action. The multiplier `t` is a base
  scalar `a` of order zero (`exists_unitsMap_eq_of_fixed`). The base unitary datum writes `a` as
  `m₀ · m̄₀` with `m₀` integral (`exists_integral_norm`). The point `z` is the upper scalar point
  with the base-changed coefficient `m₀`.

## The chart products

The remaining results are stated for `D : SimilitudeChartDatum F n`. Here `σ` is the common
cyclic generator, `scalarsₑ` embeds the units of the common algebra in the extension
multipliers, and `U = Kₑ.map νₑ`.

- `scalarsₑ_mem_unitsOrdZero`, `sq_mem_Bₑ`, `scalarAction_extendScalars`: common units of order
  zero have order zero in every relative coordinate, squares are extension multipliers, and
  base-changed multipliers are fixed.
- `commonMultipliers` (definition): the common units whose coordinates are extension
  multipliers, `Bₑ.comap scalarsₑ`.
- `mem_map_νₑ_Kₑ_iff`: the multipliers of the product level `Kₑ` are the multipliers of order
  zero in every coordinate.
- `scalarAction_mem_Bₑ_iff`, `generator_mem_commonMultipliers_iff`: the cyclic action preserves
  and reflects extension multipliers and common multipliers.
- `unitsOrdZero_le_commonMultipliers`, `sq_mem_commonMultipliers`: units of order zero and
  squares are common multipliers.
- `restrict_mem_commonMultipliers hx l`: replacing all coordinates of a common multiplier but
  the `l`-th by `1` gives a common multiplier. For odd `n`, the extension multipliers are the
  norms of the quadratic coefficient algebra (`range_multiplier_eq_normImage_of_odd`). Each
  coordinate of this condition depends on a single component of the common algebra
  (`LocalFieldRingHom.exists_eq_comp_eval`).
- `mem_commonMultipliers_of_even`: a unit with even order in every component is a common
  multiplier. It is a square times a unit of order zero.
- `even_ord_of_mem_commonMultipliers hϖ hp hx l`: suppose that no coordinate uniformizer
  `powUnitsHom ϖ (single j 1)` is a common multiplier. Then every common multiplier has even
  order in every component. Restricting `x` to the component `l` and dividing by a unit of order
  zero gives a power `p ^ k` of the uniformizer at `l` that is a common multiplier. For odd `k`,
  `p` itself would be one.
- `exists_div_eq_mem_commonMultipliers s hs hN`: a common multiplier `s` of norm one is `σ y / y`
  for a common multiplier `y`. Hilbert's Theorem 90
  (`IsCyclicAlgebra.exists_unit_div_sigma_eq_of_algebraNorm_eq_one`) gives some `y₁`. The set
  of components whose uniformizer is a common multiplier is `π`-invariant, so it is empty or
  everything. If it is everything, every unit is a common multiplier. If it is empty, `s` has
  even orders. Then the parity of the order of `y₁` is `π`-invariant, so it is constant. Either
  `y₁` or `y₁ / ϖ` has even orders, and both have coboundary `s`.

## The multiplier clauses

- `Bₑσ_eq_sup c`: `Bₑσ c = (Bₑ ⊓ fixed multipliers) ⊔ Qₑ c`, the first clause of
  `ChartQuotientMeasureComparison`. Fixed multipliers have trivial coboundary, and
  `Qₑ_le_Bₑσ` gives the other inclusion. Conversely, let `σ b / b ∈ Qₑ c`. For `c = .one` the
  multiplier `b` is fixed. For `c = .common`, `σ b / b = scalarsₑ s` with `s` of norm one
  (`scalarNorm_coboundary`, `scalarNorm_scalarsₑ`). With `y` from the previous section,
  `b / scalarsₑ y` is fixed and `scalarsₑ y ∈ Qₑ c`.
- `Kₑ_map_inf_fixed_le`: the second clause. A fixed unit multiplier is the multiplier of a point
  of `Kₑ` that is central and fixed (`exists_fixed_central` in each coordinate).
- `K₀_map_le_twistedCentralizer x`: the level multipliers of the ordinary product are
  multipliers of every centralizer. They are multipliers of central level points
  (`exists_central₀`).
- `mem_sup_of_coboundary_mem b hb hcb`: if `σ b / b ∈ U`, then `b` is a fixed multiplier times a
  unit multiplier (`exists_div_algebraMap_mem_unitsOrdZero` in each coordinate).
- `mem_Bₑσ_sup_of_coboundary c b hb u q hu hq hbuq`: if `σ b / b = u q` with `u ∈ U` and
  `q ∈ Qₑ c`, then `b ∈ Bₑσ c ⊔ U`. For `c = .common`, `q = scalarsₑ s`, and the norm of `s` has
  order zero, since the norm of `u` has order zero (`ord_norm_eq_zero`,
  `valuation_eq_one_of_ringHom`). Then `s` is a unit of order zero times an element of norm one
  (`exists_commonNorm_eq`), and the previous items apply after dividing `b` by `scalarsₑ y`.
- `νₑ_mem_of_twistedConj_ne_zero c δ φ Φ hΦ g hg`: the support condition in the last clause.
  Let `Φ` be a spherical extension of a chart function and let `Φ` not vanish at the twisted
  conjugate `g⁻¹ δ σ(g)` of a chart point `δ`. Then `νₑ g ∈ Bₑσ c ⊔ U`. The twisted conjugate
  lies in a double coset `Kₑ x Kₑ` with `x` in the chart (`IsChartSphericalExtension.support`).
  Taking multipliers gives `σ b / b = u q` as in the previous item.

The measure clauses of `ChartQuotientMeasureComparison` (`HasChartOrbitalDisintegration` and
`ChartAssociatedCentralizerMeasures`) are not treated here.
