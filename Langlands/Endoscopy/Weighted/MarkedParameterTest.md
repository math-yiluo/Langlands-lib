# Framed loop coordinates over a parameter test

Let $A$ be the parameter space with parameter $a$ and mark $x$, and
let $R$ represent the rigidified Picard functor. At a map $f:S→A$ of
schemes over the base, the pulled back parameter is the composite of the
induced map of curve families with $a$, and the new mark is $f$ followed
by $x$. The representing point `framedPoint` of a torsor with frame on
this family is a map from $S$, viewed over $A$, to the group of $R$.

`parameterTestRec` writes the structure map of $S$ as the composite
through $A$, using the commutative triangle for $f$. This reduces the
construction to the usual test projection for a scheme over $A$.
`framedPoint_test` identifies the result on a test projection with
`RigidifiedRepresentation.point`, and `framedPoint_eq_iff` characterizes
equality by isomorphism of framed torsors.

Suppose now that `TorsorCoordinates` are given at the mark and their pairs
cover the underlying objects up to isomorphism. `markingAt` uses the same
reduction and `torsorChartsOfCoordinates` to mark the resulting loop
presentation. Its point map is `framedPoint`, its gluing is the point of
the glued torsor with its given section, and its framed object at a pair
uses the specified chart applied to the torsor frame.

When the objects form a groupoid and the translating maps are a group
action with one free orbit, `markingAt_mul` applies `Marking.glue_mul`
at such an orbit. `markingAt_pair` then applies `Marking.pair_point` to
identify the class at a specified point with the class of the concrete
framed pair. These conclusions use no thinness hypothesis.
