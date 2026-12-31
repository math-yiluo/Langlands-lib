# Finiteness and uniqueness of normalized induction counts

For a fixed segment $Y=D.\mathrm{seg}(\rho,d)$ of general linear rank $m=D.\mathrm{rank}(\rho)$, `starTableInduction` proves [the existence and uniqueness statement](StarTableInduction.md) under `Tower` and `FiniteInduction`. It constructs an $\mathbb N$-linear endomorphism of finitely supported vectors on `TableIrr B`. The column of $q=(H',\tau)$ records the multiplicities in $Y\rtimes\tau$ for the selected Levis. This is the fixed-factor construction on irreducible labels motivated by the direct sum and induction action in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §C.1 (`agikms-2410-13504-v3`, `2410.13504.tex`, lines 12270–12309, SHA-256 `079265be1b1cce78d8e80a00ea4e9fd1647486b80f26bd938d09a6b9bf850a6b`).

## Support of one column

Fix $q$. The `unique` field of [the tower](StarJacquetAction.md) fixes an ambient group and determines the residual group. Here we need the reverse direction. For any $H$ with a chosen Levi over $H'$, the `family` and `degree` fields put its index in the family of $H'$ with standard degree
$$\deg(H)=\deg(H')+2m.$$
Within each family the degree determines the index, since the family retains the even orthogonal discriminant or unitary extension where applicable. The lemma `same` checks this by cases on `Index`. Then `StarTableInduction.upper` uses injectivity of `PacketTable.index` to obtain at most one such $H$.

If there is such an $H$, `FiniteInduction` supplies a finite composition series $s$ for [the normalized induction](StarTableLift.md) of the pullback of $Y\boxtimes\tau$ along the chosen Levi identification. For each graded factor $j$, let $S_j$ consist of those labels $\pi$ at $H$ whose models are equivalent to that factor. Two such models are equivalent to each other, so `TraceScalarProof.eq_of_equiv` makes $S_j$ a subsingleton. The coefficient `s.factorMultiplicity` counts the indices $j$ with $\pi\in S_j$. A nonzero count gives such an index, so the finite union $\bigcup_j S_j$ supports the vector constructed in `fiber`. Repeated factors contribute their full multiplicity.

The lemma `row` extends this vector by zero along `tableFiber B H`. Every other ambient group lacks a selected Levi over $H'$ of rank $m$, so the zero entries satisfy `InductionCount`. If no ambient group occurs, the entire column is zero.

## Linear extension and independence

`Finsupp.linearCombination` extends the chosen columns linearly, and evaluation on each basis vector gives `ActualInduction`. For two operators satisfying this condition, compare each entry of a basis column. Both entries vanish when the Levi is absent. Otherwise [Jordan–Hölder independence](../../Representation/Filtration/MultiplicityIndependenceProof.md) gives equality by `HasJordanHolderMultiplicity.unique`, even when the two witnesses use different composition series. The lemma `unique` then proves equality on all finitely supported vectors by induction using zero, sums and scalar multiples of basis vectors.
