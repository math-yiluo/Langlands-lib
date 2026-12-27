# Integral charts of a common dimension for fixed affine flags

In the proof of Proposition 3.7.1 of *Le lemme fondamental pour les algèbres
de Lie* (pp. 46–47), Ngô uses the equidimensionality of the Iwahori
Springer fibre, attributed there to Kazhdan and Lusztig [36].
`EquidimensionalFixedFlagsStatement` isolates a geometric point consequence
of that input for a generically regular parameter with finite cameral algebra
on the geometric disc. The group is split pinned over a finite field in good
characteristic. The adjoint action, characteristic map and Kostant section
are specified.

For each such datum there should be one natural number $d$ such that every
fixed flag over an algebraically closed extension of $K$ lies on a chart
$\operatorname{Spec} A$ with $A$ an integral finite type $K$-algebra of
Krull dimension $d$. The intended charts are affine opens of the reduced
irreducible components. The lattice family on the chart comes from the
projection forgetting the flag. The common dimension assertion does not
prescribe a value for $d$.

`IsFixedFlagChart` describes the point data needed from the chart. At a
geometric point $f$ the relation $C$ has a representative and consists of
all loop representatives of one Iwahori coset. Each representative is fixed
above the specialization of the lattice family at $f$. Representatives are
preserved by embeddings of algebraically closed extension fields over $K$,
and a common representative determines the point of the chart. This last
condition reflects injectivity of the inclusion on geometric points.

The statement asks only for these charts and coverage. It makes no claim
about gluing or a scheme structure on the flag functor. The module does
not prove the statement.
