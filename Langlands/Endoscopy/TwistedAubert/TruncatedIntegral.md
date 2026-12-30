# Flat truncations in inversion coordinates

`GLComplex.Columns.orbitIntegrand x a k` evaluates the column section `a` at
$w^{-1}u(t)k$, where $w$ is the permutation matrix for the stable row sort
and $u(t)$ is `inversionRadical` in the normalized intertwiner's coordinates.
The following consequences of `FlatTruncation` and the coordinate formula for
the standard integral explain how to compare this model with the compact model.

* `RowAssignment.inversion_mem_radical` places $u(t)$ in the row radical.
  An inverted pair of matrix positions is increasing before applying the
  inverse permutation. The two positions cannot be in the same row since the
  inverse permutation is strictly increasing there. The entry formula in
  `RefinementInversionCoordinates` now gives both required block conditions.
* `tits_factor` compares evaluation at the inverse Tits lift with evaluation at
  $w^{-1}$. By `Unnormalized.titsExponent_eq_of_blockIndex_eq` the diagonal
  signs are constant within each source block. The inverse sign matrix belongs
  to the compact Levi, so its action is independent of the twisting parameter.
  The supercuspidal scalar characters from `SegmentFullJacquet` show that this
  action is multiplication by one unit, the product of the character values.
* `plain_integral` uses the inverse of this unit in the output of
  `isIntertwiningIntegral_iff_coordinates`. For any operator satisfying the
  integral identity, this gives the weak integral of the flat section evaluated
  using the plain permutation. On the maximal compact subgroup the output can
  be read from `fixedMap`, with the tensor factors reindexed back to their
  original order.
* `tendsto_flat` assumes representing vectors for the weak integrals of both
  the truncations and the flat section. For each smooth functional the
  truncated scalar integrand is dominated by the norm of the full one and
  eventually agrees pointwise with it. `tendsto_cutoff_integral` then gives
  convergence of the corresponding tests on the representing vectors.
* `flat_invariant` shows that right multiplication in the compact row
  parabolic by elements of `rightStabilizer` of the original section preserves
  each truncated integrand there. Indeed the cutoff discards the whole compact
  translate or retains it, and `inducedEval_extendParameter_mul` applies on
  the retained part.
