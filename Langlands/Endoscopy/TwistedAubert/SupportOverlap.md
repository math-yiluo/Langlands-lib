# Intersections of the support filtration and its transform

In AGIKMS, arXiv:2410.13504v3, §4.3, pp. 84–86, the action on Jacquet
pieces is computed by extending the evaluation domains of supported
sections. The following internal criterion derives such domains from
pairwise calculations on the support filtration. It uses
`SupportExchange.domains` and applies to the actual normalized Jacquet
images of the columns.

Write $L_i\subset U_i$ for the consecutive steps bounding a grade.
`VanishingOverlap F T i j` says that

$$
 U_i\cap T^{-1}U_j =
 (L_i\cap T^{-1}U_j) + (U_i\cap T^{-1}L_j).
$$

The Lean formulation asks for a correction $y\in L_i$ with
$T(x-y)\in L_j$ for each vector on the left. Then $Ty\in U_j$ by
subtraction. The condition holds whenever either grade is zero.

Let $T$ and the index permutation $\tau$ be involutions. Assume this
condition for each $j\ne\tau(i)$. Starting with $x\in U_i$, descend
through the filtration containing $Tx$, subtracting corrections in $L_i$
until the index reaches $\tau(i)$ or the vector has zero transform.
This proves the lifting property. Starting with $Tx\in L_{\tau(i)}$,
one can only reach zero, so injectivity gives $x\in L_i$. These two
arguments prove `of_vanishingOverlap`.

`VanishingOverlap.descend` transfers a single such calculation from
sections to their images in the coinvariants. The acting group must
admit compact open subgroups containing any given finite set. For two
upper steps, the second pulled back under the operator, `common_average`
then gives one representative lying in both. Apply the correction there
and project. `GLComplex.Columns.overlap_of_sections` uses this argument
for the unipotent radical. `exchange_of_overlap` needs the condition
only for whole cells, since `support_vanish` treats split columns.
