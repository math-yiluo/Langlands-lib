# Comparing mixed forms on products of individual transfers

This criterion for the singular passage in Arthur, *A stable trace formula
I*, §6, pp. 86–87, Local Theorem 1′ and Propositions 6.1–6.2, applies the
subtraction of *A stable trace formula III*, §3, pp. 30–34, (3.3)–(3.4),
in one variable at a time. The local support and germ arguments are based
on Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.2.6 (5), p. 269, III.7.4, pp. 401–405, and V.1.11,
pp. 489–490, (1)–(4).

## Hypotheses

At each of finitely many nonarchimedean places \(w\) take a source Levi
inclusion \(L_w:M_w\to X_w\) in characteristic zero, an available
`LocalTriplet` on \(X_w\), a family \(A_w\) of `LeviTransfers`, and a
set \(Z_w\) of germ centres satisfying `GermCentreCover`. Assume
`DescentLaws` and `GermRegularOpen` at every chosen centre. Use the
source space \(D_w=\mathrm{sourceGeom}(M_w)\). For a centre \(a_w\)
and a subset \(U_w\) of its parameter space, write \(R_w(a_w,U_w)\) for
`germTransferRows`. Each row is an individual transposed matching
evaluation with the given matching coefficients. All its contributing
indices must be ambient regular with parameter in \(U_w\).

At finitely many real places \(v\) take induced Levi spaces with orbital
data, finite geometric outer order on the supported ambient components,
and `kEquiCharts`. Use \(E_v\) equal to `kEquiGeom` tensored with the
dual Haar line. The `kMeasuredRegular` inputs are common regular orbital
evaluations tensored with the given Haar coordinate.

Let \(H,G\) be multilinear forms in these two families of inputs. For
every tuple \(a\) of centres, assume the following.

* When each finite-place input lies in the space over \(a_w\), every
  real one-variable slice of both forms satisfies `kEquiLocal`.
* At a tuple \(y\) of measured regular real inputs, the slice of \(H-G\)
  in variable \(w\) satisfies `MixedWeightedGermSlice` at \(a_w\) whenever
  at each other finite place \(u\) the input is over \(a_u\) or belongs
  to \(R_u(a_u,\mathrm{univ})\). In particular, the weighted terms have
  paired expansions and local induction, and the total top contribution
  vanishes as a germ. These data may depend on the fixed inputs.

## Conclusion and scope

`MixedGermTransferStatement` asserts that \(H=G\) everywhere if and only
if for every \(y,a\) as above there are neighbourhoods \(U_w\) of the
parameters of \(a_w\) such that
\[
 H(\delta,y)=G(\delta,y)\qquad
 \text{whenever }\delta_w\in R_w(a_w,U_w)\text{ for all }w.
\]
The neighbourhoods work simultaneously for the rows from all the data
in the families. The criterion compares forms on the source spaces. It
does not assert a comparison on the kernels of the transfers, construct
compound forms, or supply the regular identities. It uses neither global
stabilization nor the twisted local stabilization theorem.
