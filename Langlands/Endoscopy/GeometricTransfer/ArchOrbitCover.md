# Finite preconnected covers of real algebraic sets

Mœglin–Waldspurger, vol. 1, I.5.2, p. 121, impose finite rational
conjugacy support on geometric distributions. One way to obtain finite
lists of orbits is to parametrize them by matrices satisfying algebraic
equations and then prove that the orbit is locally constant on this
parameter set. This module gives the topological part of that argument.
The result about real polynomials is derived from the cylindrical
decomposition lemmas in `Langlands.Topology.SemialgebraicTriangulation`.

A `PreconnectedCover` of $S$ consists of finitely many preconnected
subsets of $S$ covering $S$. Continuous maps onto another set push
these covers forward. For a symmetric transitive relation on $S$,
assume each point is related to all points of some relative neighborhood.
`representatives` chooses one point from each nonempty member of the
cover. Preconnected induction extends the relation to every pair of
points in that member.

`sign_cells` covers all of $\mathbb R^n$ by finitely many preconnected
sets on which a given finite list of polynomials has constant signs.
In dimension zero a single set suffices. In positive dimension the
proof first discards zero polynomials and uses `quasiMonicShear` to
make every leading coefficient in the first variable a nonzero
constant. It closes the list under nonzero derivatives in that
variable. `cylindricalAdjacency` supplies a list in one fewer variable,
to which the induction hypothesis applies. On each resulting base set,
the ordered continuous real root functions give a finite list of signs
to record, one for the difference from each root. Each realized sign
vector defines a preconnected set by `isPreconnected_cellOver`, and
the polynomial signs are constant there. Applying the shear
homeomorphism gives the desired cover in the original coordinates.

`PreconnectedCover.real` handles an arbitrary family of equations in
finitely many real variables. Noetherianity reduces its ideal to
finitely many generators. After reindexing the variables, each set
in the sign cover meeting their common zero locus lies entirely in
it. Keeping these sets covers the locus, without any boundedness
hypothesis.
