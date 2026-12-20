# Point modifications by restricted units

Let $p:Z\to Y$ be finite, flat and locally of finite presentation over an
algebraically closed field. Suppose $Z$ is a smooth proper integral curve,
and $J$ is a smooth affine group of units for $p$. Fix a modification
square on $Y$ with open piece $U$, étale piece $D$ and overlap $K$.
`UnitRestriction.IsPointParameter` says that a section $g$ of $J$ on $K$
is given upstairs by a function on $D_Z$ generating the ideal of one
reduced closed point of $Z$ pulled back to $D_Z$, with that ideal trivial
as an ideal on $U_Z$.

`UnitTorsorEquivalence.modification` transports a change of frame from
the pulled back square by the natural, equivariant comparison of points.
Apply this to the frames of the point ideal. Its pullback to $D_Z$ remains
invertible by flatness. The second frame is $g$ times the first. The
degree of the line is $-1$ by `chartClass` for the identity chart.
Consequently `modificationDegree`, the negative of `UnitRestriction.degree`,
sends this torsor to $1$. It remains invariant under deck transformations.

Choose a basis of a finite free lattice $N$ and a power $B$ of $J$ with
one factor per basis vector. For a cocharacter $n\in N$ the column map
$J\to B$ uses its integer coordinates as exponents. For $q:B\to H$,
`class_column` computes the class of any $H$-torsor modified by the image
of $g$ along this column and $q$. By `class_map_modification` it is the
extension along $q$ of the unique component of $B$ with modification
degrees $n$.

For a finite group acting on $N$ and a choice of deck automorphism for
each element, `modificationRelations` computes the differences on these
degrees. Suppose that on Picard components $q$ is surjective with kernel
the image of the simultaneous differences. Then `class_projection`
identifies the class above with the image of $n$ under the coinvariant
projection transported to the components of $H$. These hypotheses can be
supplied by `ReductionAtlas.surjective` and `DegreeRelations.exact_of_neutral`.

This derives the transition calculation for the component argument of
Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 4.10.3,
pp. 72–73, using the induced torus presentation in *Fibration de Hitchin
et endoscopie*, Lemma 6.6. The calculation assumes the presentation is
right exact on components and the given transition lifts as indicated.
