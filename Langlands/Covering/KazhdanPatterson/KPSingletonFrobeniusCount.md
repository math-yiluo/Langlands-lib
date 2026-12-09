# Irreducible subrepresentations of a product carry the first-block part of its words

## Result

`kpPair_sub_jacquet_count_ge`: let \(x\) be irreducible of rank \(d\) with uniform Jacquet module a
metaplectic tensor product of one letter \(\lambda_0\), on which the lifted \(n\)-th power of \(a\)
acts by \(z_0\); let \(W\) be irreducible of rank \(qd\) whose uniform Jacquet module has length \(L\);
and let \(T\) be an irreducible subrepresentation of a product \(P_W\) of \((x,W)\). Then for every
class predicate \(Q\),
\[
  \#_Q\, r_U(T) \;+\; \#\{\text{factors of } r_U(P_W) \text{ outside } Q \text{ with first-block scalar } z_0\} \;\ge\; L ,
\]
where \(r_U\) is the uniform normalized Jacquet module and \(\#\) counts composition factors with
multiplicity.

## Proof

By Frobenius reciprocity (`kpNormalizedJacquet_hasInducingQuotient`) the Jacquet module of \(T\)
along the shape \((d,qd)\) maps onto the metaplectic tensor product of \((x,W)\), whose uniform
Jacquet module has length \(L\) (`kpMetaplecticTensorJacquetLength`) and on which the first block
acts by \(z_0\). By transitivity of Jacquet modules (`kpLeviParabolicStages`) and exactness, the
\(L\) composition factors of that quotient are composition factors of \(r_U(T)\) with first-block
scalar \(z_0\); those not satisfying \(Q\) are also composition factors of \(r_U(P_W)\) outside \(Q\)
with first-block scalar \(z_0\).

## Sources

- E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible representations of metaplectic covers of the general linear group over a non-archimedean local field*, Representation Theory 27 (2023), 1041–1087. [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659), §3–§5.
