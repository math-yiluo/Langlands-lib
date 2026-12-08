# Iwasawa and unipotent product measures

In the Iwasawa decomposition of Shahidi (1984), pp. 76–77, the group element has
coordinates \(u(x)\operatorname{diag}(a,1)zk\). The column change \(x=aw\) moves
the diagonal to the left of the column and converts the inverse determinant
weight to the product Haar measure in the parabolic coordinates. The
compact-factorization integral then applies with the preimage of the integral
group of mass one. Testing the resulting integral equality on measurable
sets gives `generalLinearHaar_eq_iwasawaMeasureFromFactors`.

The unipotent equation of item 1, pp. 75–76, uses the coordinates
\(\operatorname{diag}(u,1)u(x)\). The column change \(x\mapsto ux\) preserves the
column measure because \(u\) has determinant one. Together with swapping the
order of the two factors this identifies the given product with the normalized
unipotent Haar measure computed by `coordinateMeasure_columnHaar`.

F. Shahidi, *Fourier transforms of intertwining operators and Plancherel measures
for GL(n)*, Amer. J. Math. 106 (1984), 67–111.
