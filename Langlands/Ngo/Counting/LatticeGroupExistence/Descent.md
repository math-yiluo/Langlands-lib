# Descending a commutative group law and its quotient sheaf

`ofProjection` starts with a surjective étale map $q:G\to Y$ over $k$ whose
fibres on every relative test $T$ are the orbits for translation by the
specified discrete subgroup $D\to G$. It equips $Y$ with a commutative group
law and proves `IsGroupQuotient` for the resulting homomorphism. The local
finite type and quasi-compactness hypotheses on $Y$ pass directly to this
group scheme.

## Constructing the group law

The namespace `Descent` adapts the construction in
`Langlands.GroupScheme.NormalQuotientGroup`. Here the projection may have an
infinite discrete fibre. The argument uses flatness, surjectivity and local
finite presentation of the projection. These properties also hold for its
square by stability under pullback and composition. Mathlib supplies the
effective epimorphisms for both maps.

The range of $D$ is a normal subgroup functor by commutativity of $G$. The
orbit condition is equivalent to $q(x)=q(y)$ precisely when $x^{-1}y$ lies
in this range. The two fibre calculations from `NormalQuotient` show that
multiplication followed by $q$ descends along $q\times q$ and inversion
followed by $q$ descends along $q$. The factorization equations also show
that the descended maps are over the base. The unit is the image of the unit
of $G$.

`hom_ext_of_lift` pulls a test point of $Y$ back along $q$. Equality of maps
can be checked on this cover, where the test point has a lift. The formulas
for the operations on lifts and their naturality prove the group laws, using
three successive pullbacks for associativity. `groupObj` evaluates these
identities on projections to obtain a categorical group object. Its structure
makes $q$ a homomorphism. Commutativity follows by cancelling $q\times q$ in
the equation for the braiding.

## Identifying the sheaf quotient

`sheafQuotient` treats a general free action. Its canonical fppf sheaf
coequalizer map is locally surjective and has exactly the given orbits as
its fibres by `SchemeAction.quotientMap_eq_iff`. The represented projection
is locally surjective because it is an étale surjection.
`exists_iso_of_locallySurjective_of_same_kernel` thus gives an isomorphism
compatible with the two quotient maps. The proof transports the coequalizer
along this isomorphism. In `ofProjection`, freeness follows from cancellation
in the group and monicity of the inclusion.
