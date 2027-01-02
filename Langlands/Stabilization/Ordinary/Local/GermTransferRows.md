# Testing a germ by individual transfers

The singular passage for Local Theorem 1′ in Arthur, *A stable trace
formula I*, §6, pp. 86–87, involves inputs from individual endoscopic
data. The following local criterion concerns the source Levi. It combines
the support principle in Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, II.2.6 (5), p. 269, with the regular germ
argument of III.7.4, pp. 401–405. The weighted terms enter through
`MixedWeightedGermSlice`, based on (3.3)–(3.4) of Arthur, *A stable
trace formula III*, §3, pp. 30–34.

## Rows and parameters

Fix a source Levi inclusion \(L:M\to X\) over a nonarchimedean local
field of characteristic zero. Take `E : LeviTransfers L` and a centre
`D : GermCentre M` with parameter \(p\) on regular indices and value
\(c\). Assume `DescentLaws` and `GermRegularOpen L D`. The latter means
that for each ambient regular index \(k\) there is a neighbourhood of
\(p(k)\) whose inverse image consists of ambient regular indices.

For a subset \(U\) of the parameter space, `germTransferRows E D U`
consists of the transposes \(T_i^* e'_j\) of regular matching evaluations
for individual transfers in \(E\). Every index \(k\) in the support of
row \(j\) must be ambient regular and satisfy \(p(k)\in U\). The tests
and transfers are the orbital quotients and matching maps of the given
data. Thus the normalized row is
\[
 T_i^* e'_j=\sum_{k\in\operatorname{supp}(a_{ij})}a_{ij}(k)e_k
\]
with the coefficients of `pair.rows`. No additional weights or averages
are inserted. A row of empty support gives zero.

## Criterion

`GermTransferRowsStatement` gives three conclusions.

1. All these rows lie in `regularGeom L` for every \(U\).
2. For open \(U\), a source quotient test vanishes on all ambient regular
   evaluations with parameter in \(U\) if and only if it vanishes on the
   indicated individual rows.
3. Let \(b\) be a linear functional on `sourceGeom M` satisfying
   `MixedWeightedGermSlice L D b`. Then \(b\) vanishes on the geometric
   distributions over the centre if and only if it vanishes on the
   individual rows over some neighbourhood of \(c\). This neighbourhood
   works for the entire family of rows.

The third conclusion allows test terms and weighted defects with paired
expansions and local induction, subject to cancellation of the total top
term as a germ. The criterion assumes the geometric image equality of
`LeviTransfers` and the stated openness. It does not supply regular
comparison or identify the weighted slices of compound forms. It uses
neither global stabilization nor the twisted local stabilization theorem.
