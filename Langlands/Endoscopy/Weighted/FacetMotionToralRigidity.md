# The pointwise stabilizer of the toral tangent space

For a split chart over the residue field, `SplitChart.torus_of_fixes_tangent`
shows that a geometric point fixing every toral tangent vector belongs to
the chart torus. Under the Waldspurger bound, every absolute root gives a
nonzero linear form on the toral tangent space. Indeed its value on its own
coroot is two, which is nonzero whenever there is a root. Over the infinite
algebraic closure the finitely many proper kernels cannot cover the space.
This gives a regular point, also when there are no roots.

The chart supplies a toral tangent above this point. Its root discriminant
is a unit, and `weyl_isUnit_of_good_bar` gives invertibility of the Weyl
order. The full centralizer of this one tangent vector is represented by
the pinned torus by `GeometricLie.weylUnitCentralizer`. Compatibility of
base change with the adjoint action puts the original point in that
centralizer. Thus the toral rigidity hypothesis in `originRestriction_of_sections`
follows from the numerical hypotheses on the datum and residue field.
