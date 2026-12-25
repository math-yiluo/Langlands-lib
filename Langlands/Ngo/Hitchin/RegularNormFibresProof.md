# Splitting the norm by extension from one sheet

`Langlands.Ngo.Hitchin.regularNormFibres` proves
`RegularNormFibresStatement`. It provides the regular fibre connectedness
used in the marked component comparison for Ngô, Propositions 4.10.3 and
5.5.1. The proof splits the norm over a geometric point of the regular
open by extending units by one on the other sheets. Then both the fixed
group and the kernel of the norm are retracts of a geometrically connected
group on the geometric fibre.

## Lifting through the norm

For a test $V$ over the open $O$ and a chosen lift $l$ of $V$ to the cover,
`UnitRestriction.fixedNorm_lift` lifts every fixed point over $V$ through
the norm. The lift $l$ gives a sheet in $V\times_Y Z$ which is open by
étaleness and closed by separatedness of $p$ (`sheet_open`, `sheet_fst`).
For each coordinate restrict the fixed point to this sheet and extend its
unit by one elsewhere using `ExtendsByOne.exists_of_section`. Geometric
freeness separates each nonidentity translate of the sheet from the
original one (`deckSheet_disjoint`, applied with the uniqueness part of the
hypothesis). Consequently the formula `sheetValue_inducedAction` gives one
for every nonidentity factor in the norm on the chosen sheet. The identity
factor is the original coordinate. Transitivity of the deck action and
`fixed_ext` identify the norm of the constructed point with the given fixed
point on all of $V$, since both are fixed and agree on the sheet.

## The section over a geometric point

`UnitRestriction.connected_regular_norm` treats a point $y\in O$. Let $T$
be the geometric point above $y$. The cover admits a lift of $T$ since it
is surjective and locally of finite type
(`exists_point_lift_of_locallyOfFiniteType_surjective`). Apply the
preceding construction on $F\times_Y T$ to its projection to the fixed
group $F$, with the lift composed with the projection to $T$. This gives
a map $s$ from $F\times_Y T$ to the source $K$ whose composite with the
norm $n$ is the projection, that is a section of the norm after base
change to $T$.

## Retracts

For any group homomorphism with such a section, the target and the kernel
are retracts of the source as schemes over $T$
(`connected_products_of_section`). For the target the retraction is
$(n,\mathrm{pr}_T)$ with section $(s,\mathrm{pr}_T)$. For the kernel the
retraction sends $x$ to $s(1)s(n(x))^{-1}x$. The factor $s(1)$ ensures that
this restricts to the identity on the kernel even for a section that does
not preserve the identity. The proof uses `kernelPointsEquiv` to factor the
formula through the scheme kernel. A retract of a connected scheme is
connected because the retraction is a continuous surjection.

The power of the restriction of units has geometrically connected fibres by
`UnitRestriction.geometricallyConnected` and `PowerCoordinates.connected`;
the latter uses smoothness of $J$. Hence its fibre over the one-point
scheme $T$ is connected, and so are both retracts
(`connected_pullbacks_of_section`). These are the geometric fibres of $F$
and of the kernel of the norm at $y$. The geometric fibres map onto the
residue fibres (`connectedSpace_residueFiber_of_geometricFiber`), which are
therefore connected as well.

The hypotheses `LocallyOfFiniteType p` and `IsSeparated p` used above
follow from properness of $p$ in the statement.
