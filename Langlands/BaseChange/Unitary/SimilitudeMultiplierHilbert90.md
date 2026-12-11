# Hilbert's Theorem 90 for the multipliers of unramified unitary similitudes

The module `Langlands.BaseChange.Unitary.SimilitudeMultiplierHilbert90` proves that the
multipliers of norm one of the upper similitude group of an unramified similitude datum are
coboundaries `σ(a) / a` of multipliers. Here `D : UnramifiedSimilitudeDatum F n` has cyclic
scalar algebra `L = D.extension.L` over the nonarchimedean local field `F` of characteristic
zero, with generator `σ = D.generator`, and `D.upper` is the similitude model over `L`.

The statement is derived. It is the analogue for the multiplier torus of a step in Kottwitz,
*Base change for unit elements of Hecke algebras*, §4, pp. 249–250. There, for a central
torus `Z` that is a product of copies of `Res_{F'/F} G_m`, the norm map induces an
isomorphism used to compare twisted orbital integrals. For `n` odd the multipliers of the
similitude group are norms from a quadratic algebra rather than all units. The proof below
therefore uses local class field theory for the unramified quadratic coefficient fields.

## Definitions (for a similitude model `C` over a commutative topological ring `S`)

- `SimilitudeModel.IsNormOn e x` says that after multiplication by `e` the coefficient `x`
  agrees with a coefficient norm: `e · (m · m̄) = e · x` for a unit `m`.
- `SimilitudeModel.normSupport x` is the idempotent of the coefficient algebra equal to `1`
  at every index `w` exchanged by the involution, and at every fixed index `w` where
  `x_w = y · c_w(y)` for some `y : B_w`. It is `0` at the remaining fixed indices.

## Results on the norm support

- `normSupport_apply_eq_zero_or_one`, `isIdempotentElem_normSupport` and
  `coefficientConjugation_normSupport`: the norm support is an idempotent fixed by the
  coefficient conjugation.
- `isNormOn_normSupport`: a unit `x` fixed by the conjugation is a coefficient norm on its
  norm support.
- `mul_normSupport_of_isNormOn`: an idempotent `e` on which `x` is a coefficient norm
  satisfies `e · normSupport x = e`.
- `isNormOn_map` and `normSupport_map`: a ring automorphism `ρ` of the coefficient algebra
  commuting with the conjugation transports local norms, and
  `ρ (normSupport x) = normSupport (ρ x)` for conjugation-fixed units `x`.
- `normSupport_norm_mul`: multiplying `x` by a coefficient norm `m · m̄` does not change the
  norm support.
- `coefficientConjugation_involutive`: the coefficient conjugation is an involution.

## Main results

- `UnramifiedSimilitudeDatum.exists_normImage_coboundary_eq`: if `t : Lˣ` lies in
  `D.upper.normImage` and `D.scalarNorm t = 1`, then `σ(a) / a = t` for some `a` in
  `D.upper.normImage`.
- `UnramifiedSimilitudeDatum.exists_range_multiplier_coboundary_eq`: if `t` is a multiplier
  of the upper similitude group and `D.scalarNorm t = 1`, then `σ(a) / a = t` for a
  multiplier `a`. For `n` even every unit is a multiplier
  (`range_multiplier_eq_top_of_even`) and Hilbert 90 for the cyclic algebra `L` suffices.
  For `n` odd the multipliers form the norm image (`range_multiplier_eq_normImage_of_odd`)
  and the previous result applies.

## Proof of `exists_normImage_coboundary_eq`

Hilbert's Theorem 90 for the cyclic algebra `L`
(`IsCyclicAlgebra.exists_unit_div_sigma_eq_of_algebraNorm_eq_one`) gives `y : Lˣ` with
`σ(y) = t · y`. Let `x` be the scalar of `y` and `ρ = D.coefficientAction` the action of the
generator on the coefficients. It commutes with the conjugation and acts on scalars by `σ`.
Write `C.scalar t = m · m̄`. Then `ρ(x) = m · m̄ · x`, so the idempotent
`E = normSupport x` satisfies `ρ(E) = E`. Since `E` is fixed by the conjugation, it is a
scalar `z`. Then `σ(z) = z`, so `z` comes from an idempotent of the field `F`, and `E` is
`0` or `1`.

- If `E = 1`, then `x` is a coefficient norm (`isNormOn_normSupport`) and `a = y` works.
- If `E = 0`, then every index is fixed and `x_w` is not of the form `y' · c_w(y')` at any
  `w`. By `exists_mul_conj_eq_iff_even_ord` its normalized order is odd at every `w`. Let
  `ϖ = localUniformizer F`. The scalar of `ϖ` has order one at every fixed factor
  (`discreteValuation_scalar_algebraMap`). So `a = y · ϖ` has even order at every factor,
  and is a coefficient norm by `exists_mul_conj_eq_iff_even_ord` and
  `mem_normImage_iff_forall_fixed`. Since `σ` fixes `ϖ`, `σ(a) / a = σ(y) / y = t`.
