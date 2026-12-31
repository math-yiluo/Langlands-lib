# Regrouping simultaneous classes with nonzero weight

In James Arthur, *A stable trace formula II. Global descent*, (1.4)
on pp. 12–13, only bounded elliptic semisimple classes contribute to the
outer sum. The following is a sufficient criterion for that regrouping of
the invariant coefficient. The simultaneous classes retain the unipotent
part and its rational stabilizer as in *A stable trace formula I. General
expansions*, (2.4) on pp. 27–28.

For a fixed label and levels, `RawInvariant.ClassMass` requires a complex
function on the simultaneous classes to vanish at weight zero. At nonzero
weight it must agree with the mass of every realized row meeting the levels
and carrying this label. This allows classes with no realized row. The
condition imposes no equality between measured row values at weight zero.
For a class \(c\) with factor \(b(c)\), `ClassFactors.classMass` uses

\[
  m(c)=\frac{\operatorname{weight}(c)\,b(c)}
   {\operatorname{unitOrder}(c)\,\operatorname{componentOrder}(c)}.
\]

The denominator includes the order of the rational component stabilizer
of the unipotent class in (2.4) and the order of its central-unit
stabilizer in (2.6), p. 30 of *General expansions*.

For a function of finite support the support of its fibre sums is contained
in the image of the support under semisimple projection. `sum_fibreSum`
regroups the sum along this projection using unconditional summation,
converting all sums back to finite sums by finite support. A class of nonzero
weight supplies a bounded elliptic representative of its semisimple image.
Thus each fibre without such a representative has zero sum.
`ClassMass.rationalSum` assumes conversely that every nonzero outer weight
has a bounded representative and that on the fibres with representatives
the sum equals the specified function. There the outer weight is one.
Independence of representatives gives `HasRationalSum`, including the
support assertion, for every choice of outer representatives.

`MeasuredOrbit.fibreSum_eq` proves the required equality on a fibre from
measured rows in a rescaled distribution block. The local section meets the
quotient levels and the bounded elliptic representative gives weight one.
The row selection formula therefore evaluates the sum of the selected
masses at the block value. The selection bijection identifies the selected
rows with the simultaneous classes over this semisimple image. Each selected
row has nonzero weight. Relabelling a selected row in the rescaled
ambient basis preserves its mass. Write \(y_j\) for this relabelled row
and \(e=A.\mathrm{orbital}(a)\) for the chosen label. Restoring the
original basis multiplies the orbital ratio by \(w(e)\). The restored
row is realized, so `InvariantRow.restore_mass` gives

\[
  m(c_j)=\operatorname{mass}(\operatorname{restore}_w y_j)
        =w(e)\operatorname{mass}(y_j).
\]

The label need not be regular. The factor \(w(e)\) remains in the sum
and converts the block value to the original measured orbit value by
`MeasuredOrbit.values`. These arguments assume the indicated rows and
do not assert the existence of an ambient coefficient expansion.
