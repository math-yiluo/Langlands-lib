# Endoscopic products for rational Levi spaces

`LeviProductsStatement` applies the construction of Mœglin and Waldspurger,
*Stabilisation de la formule des traces tordue I*, I.3.2–3, pp. 58–61,
to all rational Levi spaces of a triplet in one ambient matrix chart.
The field has characteristic zero and the continuous homomorphism from
the topological group $W$ to the absolute Galois group has dense range
and satisfies `FiniteWeilDescent`. This last condition asks that maps to
finite groups with open kernel factor through finite Galois quotients.

For each Levi space one obtains an adapted pinning, and for each Levi
pinning a `LeviChart` and a triplet $U$ for the Levi with the induced
automorphism. Throughout, the maximal tori and their inclusions are defined
over the ground field. Chambers and root vectors may be geometric. An
ambient cocycle represents the prescribed class exactly when its matrices
are the matrices of some representative of the class of $U$.

`LeviChart.Products` allows **any** two representatives of these respective
classes. It supplies an equivalence of the two types of matrix endoscopic
data for the Levi, changing the reference cocycle to the ambient one.
It preserves the subgroup, twisted element and actual cocycle of each
datum, ellipticity and every equivalence witness.

For each resulting Levi datum $D$, `RationalProducts` supplies a central
normalization and all products at Weil-fixed central translates with the
specified ambient cocycle. Each product uses the connected dual centralizer
and its product with the extension of $D$. It gives the dual and extension
intersections and a simultaneous quasi-split rational realization of the
Levi inclusion with the prescribed matrix cocharacter. The set of elliptic
classes of joint fixed translations is finite at every such translate, and
an elliptic Levi datum has an elliptic extension. The rational realization
here concerns groups with their pinned dual models. The construction of
twisted spaces over them is separate.

For any central normalization $z$ and product $E$ at $wz$ with $w$ in
the Weil-fixed Levi center, `productFiber` counts joint Weil- and twist-fixed
central translations modulo the ambient center giving products equivalent
to $E$ by the Weil-fixed Levi center. The fiber is nonempty and finite.
Its cardinality is the absolute determinant of $1-\mathrm{rotate}$ on
`S.realSpace` modulo the sum of the fixed space and the ambient flat.
Here $S$ is the zero face of the chart cocharacter with the finite image
of the star action, and the based twist defining `rotate` is the inverse
pinned twist. Each class of this fiber belongs to `ellipticClasses` at
$z$ exactly when $E$ is elliptic.
