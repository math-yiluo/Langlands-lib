# Rational toral grades and the split torus

Let \(k\) be a finite residue field, \(\Omega=\bar k\), \(p=\operatorname{char} k\)
and \(q=|k|\). For a transport \(t\) and rational position \(v\),
`Transport.toralGradeSpan` is the \(\Omega\)-linear span in
\(\operatorname{Hom}_{\mathbf Z}(D.X,\Omega)\) of the vectors \(X\) such that
\((X,0)\in t.\mathrm{grade}(v,d)\) for some rational \(d\) of denominator
prime to \(p\). Here \(0\) records the vanishing of every root coordinate.
The span is taken **after** imposing the rational grade equations.

This construction isolates the split geometric step in the centralizer
problem of `FacetInclusionCentralizer`. Assume a chart realizes \(t\),
\(v\) satisfies `t.Position`, `WaldspurgerGood N p` holds and the rank
of \(D.X\) is at most \(N\).

* `Transport.toralGradeSpan_eq_top` says that this span is the whole toral
  space. The root values at \(v\) may have denominators divisible by \(p\).
* `SplitChart.exists_point_of_fixes_toral_grades` applies to a split chart
  \(S\) on the same root set. If the adjoint action of a geometric point
  \(g\) fixes the expansion by \(S\) of every such purely toral grade
  vector, then \(g=S.\mathrm{point}(z)\) for a torus point \(z\).
  This conclusion concerns the split group over \(\Omega\). Passage from
  a full fixer to this group and lifting torus points to the local field
  are separate issues.

## Proof of spanning

For purely toral vectors the root equations are automatic. Hence we may
compute at an auxiliary position with tame root values. The finite weight
image \(H\) has order prime to \(p\) by the lattice bound.
`SpecialTame.exists_average` gives the sum of the weight translates of \(v\).
Subtracting this sum divided by \(|H|\) preserves the position equations.
The root values of the difference have tame denominators since the shifts
do, by `denominatorStatement`.

Use `transportGeneration` at this auxiliary position. On the toral space
the inertia generator acts by precomposition with the inverse weight, giving
a linear operator \(T\) with \(T^m=1\) for \(m\) prime to \(p\). The
Frobenius action \(\Phi\) is \(q\)-semilinear and satisfies
\(\Phi T=T^q\Phi\). Each vector is periodic under \(\Phi\). Indeed, the
degree of its finite field of values times \(|H|\) is a common multiple
of periods for the scalar and weight actions.

The polynomial \(x^m-1\) is separable, so the eigenspaces of \(T\) span.
For an eigenvector of eigenvalue \(a\), its Frobenius image satisfies the
eigenvector equation for \(T^q\) with scalar \(a^q\). Raising to an inverse
of \(q\) modulo \(m\) recovers the equation for \(T\) with scalar \(a\).
Thus `PeriodicFrobenius.span_fixed` applies on each eigenspace.

Write \(a=\zeta^{-n}\) using the primitive \(m\)-th root supplied by
`transportGeneration`. A Frobenius-fixed vector in that eigenspace, with
zero root coordinates, belongs to the geometric grade of depth \(n/m\) by
`Transport.mem_geometricGrade_iff_act_eq`. It belongs to the rational
grade by `frobeniusGradeStatement`. Its toral equations are unchanged
at the original position, giving the required generators there.

## Proof of the centralizer assertion

Linearity and the spanning result imply that \(g\) fixes the expansion of
every toral vector. Over the infinite field \(\Omega\) we can choose one
outside all root hyperplanes. Each root functional is nonzero since its
value on the associated coroot is \(2\), nonzero under the bounds in the
presence of a root. `SplitChart.toral` identifies the expansion with a
toral Lie vector after base change, compatibly with the adjoint action by
`Lie.kernelBaseChangeLinearEquiv_adjoint`. Regularity makes the discriminant
a unit, and `weyl_isUnit_of_good_bar` makes the Weyl group order a unit.
`GeometricLie.mem_range_of_toralVector_fixed` now gives a torus preimage
of the base-changed point. Transporting back yields the claimed equality.
