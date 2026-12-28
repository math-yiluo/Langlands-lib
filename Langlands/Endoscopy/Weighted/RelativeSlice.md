# Relative normalization of the equisingular unit slice

This is a sufficient criterion for the local comparison used in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.2, pp. 185–186 and II.4.5, pp. 304–305. It combines
`RelativeClass`, `RationalRadical` and `UnitSliceProof`.

## The point formulas

Use a rational twisted Levi chart $P$ with cocharacter $\chi$ and twist
$\theta$. Given the quotient map and the semisimple specialization and
conjugacy conditions of `ClassChart`, `RationalRadical.classes` supplies
the chart $C$ using the continuity of the Levi coordinate and the fact
that every point action fixes $\chi$. Write $\Delta=C.\mathrm{value}$.
`LeviSlices.relative` sets the ratio at $y$ to $|\Delta(y)|_F^{1/2}$,
using the residue normalized absolute value. All other data stay fixed.

`EquisingularIntegrals` requires point formulas at each equisingular
$x$ where the character is trivial on the stabilizer. They use a single
Levi distribution $\tau$ and the two quotients of `OrbitMeasures` with
the same Haar normalization on a closed centralizing subgroup. The Levi
formula for $\tau$ on every test includes absolute integrability. The
other formula evaluates $R.r(\tau)$ by the ambient twisted weighted
integral of the unit. Both orbital integrands are at $x$. Both
**discriminants** use the semisimple specialization $s(x)$, with the
zero weight action for the Levi and the full adjoint action for the
ambient group. These point formulas are assumptions on the realization of
the distribution and of the ambient form.

## From points to the whole fibre

In characteristic zero for a connected reductive group and a twist of
finite geometric outer order, `pointIntegrals_of_equisingular` uses
$\Delta(y)\ne 0$ to establish equisingularity on the fibre. The
transverse block at $s(x)$ has determinant of one minus its action equal
to $\Delta(y)$. The Levi factor is nonzero and the product of the two
blocks gives the ambient discriminant by `ClassChart.blocks`. This proves
the point integral hypothesis for the normalized slice.

Under the topological hypotheses of `unitSlice`, unitarity, continuity
of the inverse Levi group identification and Iwasawa decomposition for
the transported radical, `relative_unit` applies at every $c$ with
$\Delta(c)\ne 0$. The determinant stays nonzero on a neighbourhood of
$c$ by continuity. The rational chart gives contraction and isolation
along the fibre of $c$. Now `unitSlice` gives `UnitData` and `AtClass`,
including proper incidence on a neighbourhood, ambient integrability in
the point formulas, local constancy of the ratio and generation by the
sliced integrals.
