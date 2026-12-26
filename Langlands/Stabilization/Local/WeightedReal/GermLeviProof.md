# Proof of restriction of the inverse logarithmic row

`germLevi` proves `GermLeviStatement`. It verifies the use of recursively
computed coefficients in Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1 (2016), V.6.2, p. 566, remark (1), and
p. 567, equations (4)–(5).

## The Levi interval

Choose a point \(x\) defining the Levi space \(K\), so that \(K\) is the
Levi space of \(x\). A root vanishes at \(x\) exactly when it vanishes on
\(K\) (`restrictedRoot_eq_zero_of_pairing_eq_zero`). Thus
\(T=\) `rootsAt R K` is the root set `leviRoots R (posSet R x)` of the
face determined by \(x\) (`leviRoots_posSet_eq_filter`), hence a root set
(`isRootSet_leviRoots_posSet`), and intersecting its root hyperplanes
gives \(K\). Since \(x\) belongs to \(K\subseteq a\), the space \(a\)
remains a Levi space for \(T\) (`isLeviSpace_leviRoots`). The same lemma
applies to every ambient Levi space between \(K\) and \(a\), which gives
one inclusion of the interval equality.

Conversely, any \(T\)-Levi space contains the central space \(K\) of
\(T\) (`centralSpace_le_of_isLeviSpace`). Choose a point in it regular for
the restrictions of all ambient roots (`exists_isRegular`). The
hyperplanes from \(T\) through this point already cut out the space
(`IsLeviSpace.eq_leviSpaceOf_of_regular`). Every additional ambient root
vanishing at the point vanishes throughout the space by regularity, so
the space is an ambient Levi space. This proves
\[
 \mathrm{leviSpaces}(T,a)=\{L\in\mathrm{leviSpaces}(R,a) : K\subseteq L\}.
\]

## Tables and common values

`projectedCorrection_spec` puts each required projected sum in the
logarithmic algebra. Setting the entries off the comparable pairs of the
interval to zero gives one table, for \(R\) and likewise for \(T\). For
any two tables, in the entry indexed by \(K\subseteq J\subseteq L\) the
roots vanishing on \(J\) are already in \(T\), so `rootsAt` gives the same
finite set for both systems. The projected sums therefore use the same
roots and have the same values at a common point.

`germRestriction` provides the common regular point: a point \(H\) regular
for \(R\) is regular for \(T\) (`restrictRegular`), and for the smaller
root system translating it by any element of \(K\), its central space,
keeps it regular and does not change the value of any logarithmic
function. Hence every table entry for \(T\) at \(Y\) equals the
corresponding entry for \(R\) at \(H\) whenever \(Y-H\in K\).

## The inverse rows

The private lemma `row_formula` evaluates the defining recursion of
`inverseRow` at one point by applying the evaluation linear map to the
sum. The private lemma `same_row` compares the two scalar recursions by
well-founded induction on the codimension of \(J\). Both rows equal one
at \(J=a\). Each summand uses an \(L\) strictly containing \(J\), hence
containing \(K\), so restricting the ambient sum to the interval drops
only zero summands. Each remaining summand occurs on both sides with the
same table entry and, by induction, the same preceding inverse
coefficient. At \(J=K\) the common sign `expansionSign a K` and scalar
multiplication on \(d\) give the identity of the evaluated lifts
`evalLift`.
