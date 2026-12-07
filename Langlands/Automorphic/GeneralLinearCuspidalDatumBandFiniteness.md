# Finitely many rational cosets meet a compact band of projected heights

Fix a number field \(F\) and a block shape of \(\mathrm{GL}_n\) with blocks of
sizes \(d_j + 1\) (`cuspidalDatumShape d hd`) and block parabolic \(P\). Write
\(H\) for the height vector `cuspidalDatumHeight d hd` and \(\mathrm{pr}\) for
the projection `cuspidalDatumCentreProjection d` along the central direction.

## Statements

- `CuspidalDatumBandFinitenessStatement F d hd` (proved by
  `cuspidalDatumBandFiniteness`): if \(n > 0\), \(E\) is a compact set of
  projected heights and \(g\) is a norm-one adelic point of the group scheme
  \(\mathrm{GL}_n\), then only finitely many rational cosets \(c\) of the block
  parabolic (`EisensteinConstantTerm.AmbientCosets` of the rational image of
  \(P\) in the rational points) satisfy \(\mathrm{pr}\,H(c\,g) \in E\).
  `cuspidalDatumProfileCosetCount` supplies a rationally invariant band
  containing every norm-one point with projected height in \(E\), together with
  a finite bound for the nonnegative periodization of its indicator at \(g\).
  The cosets in question satisfy \(c\,g \in\) band because rational points have
  norm one, and a sum of zeros and ones that is finite has finite support
  (`ENNReal.finite_const_le_of_tsum_ne_top`).
- `cuspidalDatumCentreProjection_height_rational_mul`: for a rational point
  \(q\) of the block parabolic, \(\mathrm{pr}\,H(q x) = \mathrm{pr}\,H(x)\).
  By `cuspidalDatumHeight_parabolic_mul`, \(H(qx) = H_P(q) + H(x)\), and
  \(H_P(q) = 0\) by the product formula (`determinantNorm_rational`).
- `finite_cosets_cuspidalDatumCentreProjection`: the same finiteness on adelic
  matrices. For \(n > 0\), a compact \(E\) and an adelic matrix \(g\) whose
  group-scheme point has norm one, the set of cosets
  \(c \in P(F)\backslash \mathrm{GL}_n(F)\) (quotient by `rightRel` of the
  rational block parabolic) with \(\mathrm{pr}\,H(c\,g) \in E\) is finite.
  The two coset spaces are identified through `rationalSubgroupEquiv`. Changing
  the representative of a coset multiplies on the left by a rational point of
  the block parabolic, which does not change the projected height.
- `exists_bound_cuspidalDatumHeightShift`: for every adelic point \(a\) the
  increment \(c_a(g) = \mathrm{pr}\,H(ga) - \mathrm{pr}\,H(g)\)
  (`cuspidalDatumHeightShift`) is bounded. It is left invariant under the block
  parabolic, every point is a parabolic point times a point of the compact
  standard maximal compact subgroup, and \(c_a\) is continuous.

These facts make the pseudo-Eisenstein sums at a norm-one point finite sums
over the cosets whose projected height lies in a fixed compact set, uniformly
under right translations by a compact set of points times a fixed point.
