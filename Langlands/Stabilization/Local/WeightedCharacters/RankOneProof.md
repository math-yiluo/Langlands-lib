# Regularity and growth of the rank-one sum

The theorem `rankOne_regular` proves `RankOneStatement`, the passage from
opposite weights to the full sum in Mœglin–Waldspurger, vol. 2, X.4.1,
pp. 1178–1179 and 1182–1183. It uses the cancellation theorem
`pairedRatio`, which proves `PairedRatioStatement`.

## The symmetric derivative of one pair

Four lemmas in the namespace `OppositeWeights` treat one pair of opposite
weights `D`.

- `regularPair_normal`: `D.regularPair` is in meromorphic normal form at every
  point, because it is defined by conversion to normal form on the whole plane.
- `regularPair_eq`: `D.regularPair` agrees on punctured neighborhoods with the
  symmetric logarithmic derivative of the two ratios. The two ratios are
  meromorphic by `weightRatio_nonzero` applied to the partial $L$-functions,
  so the symmetric combination of their logarithmic derivatives is
  meromorphic, and conversion to normal form changes a meromorphic function
  only at isolated points.
- `regularPair_analytic`: at a purely imaginary point, the second part of
  `pairedRatio` supplies an analytic germ with the same punctured values; its
  hypothesis, that the Euler polynomials of the backward weight are the
  conjugates of those of the forward weight, holds by the definition of
  `OppositeWeights`. Analytic
  germs are in meromorphic normal form, and two functions in normal form that
  agree on a punctured neighborhood agree on a whole neighborhood, so
  `D.regularPair` is analytic there.
- `regularPair_scaled`: multiplication by the nonzero real slope sends
  punctured neighborhoods into punctured neighborhoods. After this change of
  coordinates, distributing the absolute slope over the symmetric expression
  gives the two terms of `rankOneSum` for this pair.

## The four conclusions

1. Meromorphy: each summand of `rankOne` is a constant times the composition of
   `D.regularPair` with multiplication by the slope, and finite sums preserve
   meromorphy.
2. Agreement with `rankOneSum`: the index set is finite, so the punctured
   agreements of `regularPair_scaled` hold simultaneously for all pairs.
3. Holomorphy on the imaginary axis: multiplication by a real slope preserves
   the imaginary axis, so `regularPair_analytic`, composition and finite sums
   give analyticity of `rankOne`.
4. Integrability: apply `WeightedL1.comp_equiv` to multiplication on the real
   line by the slope; this also permits the change from Lebesgue measure to an
   arbitrary Haar measure. Multiply by the absolute slope
   (`WeightedL1.const_mul`) and use `WeightedL1.mono` to raise every exponent
   to their finite supremum. The sum of the finitely many integrable functions
   is integrable.
