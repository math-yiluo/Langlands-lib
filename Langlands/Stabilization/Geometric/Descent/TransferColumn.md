# A transfer column on the support of a stable coefficient

The comparison of extended transfer factors in James Arthur, *A stable
trace formula II. Global descent formulas*, (4.6), is used in §6 only
under the stable unipotent coefficient in (6.2) and (6.3). This module
specifies the ordinary column and the regular comparison data that can
be held fixed as this stable index varies.

`Column` presents an ordinary label by a Jordan slice, a trivial local
rational component group and an ordinary unipotent coordinate whose
adjoined index is the given label. The point need only be local at the
chosen places. In the case of a bounded rational lift with simply
connected derived group in the quotient, `Column.ofInner` uses
`InnerSlice.coordinate` and the inverse law of the Jordan bijection.

`ColumnData` fixes the column, the resolved stable descendant term, an
occurrence of its setting in a system with `DerivedSystem`, a change of
derived coordinates, a lower transfer map and `RegularData`. A present
lower image must belong to the unipotent part for the derived labels
with nonzero coefficient. `theta` is the product of the local quotient
limits. `delta` is the lower transfer entry on the selected ordinary
coordinate, extended by zero off the derived subset.

For a stable unipotent label $b$ with nonzero descendant coefficient,
`derived_of_ne` identifies the coefficient family with the resolved
family at the specified setting and uses `DerivedSystem.support` to
show that $b$ is in the derived subset.

Assume `ExtendedTransferStatement` and the comparison data `P` of
`ColumnData`. Fix an admissible ordinary label $a$, as on p. 73 of
Arthur II. For such a $b$ let $t$ be any ambient stable label whose
distribution is the stable Jordan transport of $b$. Then `entry` uses
the ordinary Jordan equality to give `L.entry t a = P.theta * P.delta b`.
The zero extension makes no claim about transfer of nonderived indices.
