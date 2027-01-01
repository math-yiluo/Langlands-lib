# Central representatives at all places

This is the group-scheme specialization of the central lift in
`DescentCentralLiftStatement`, the change of representative in VII.7.3.
Let $i:I\to G$ be an inclusion over a number field, with $I$ connected
reductive and $G$ smooth affine. Let $j:Z\to I$ represent the
scheme-theoretic centre, with $Z$ a commutative group scheme.

`PlaceDescent.selected i K` consists of global representatives whose
localizations at every place meet the prescribed sets $K_v$ up to the
left action of the subgroup and the right action of fixed points.
`centralAt i v` tests whether the boundary cocycle of the local
representative takes values in the scheme-theoretic centre of $I$.
By `mem_centralAt_iff`, this is the same as taking values in the image
of $j$ on points over the algebraic closure of the completion.

If each $K_v$ is contained in `centralAt i v`, `centralLift` shows that
every selected $y$ admits a selected $w=i(a)y$ in the same double class
whose boundary lifts to a locally constant cocycle of $Z$. In particular
the boundary commutes with all geometric points of $I$ and conjugation
by $w^{-1}$ on the embedded subgroup is Galois equivariant. The map
on first cohomology induced by $j$ has every selected class in its image.

The proof constructs the adjoint quotient $p:I\to A$ using
`adjointQuotientExistence`. It is surjective on geometric points and
its kernel there is the image of $j$. The same description of the kernel
on local points kills the prescribed local cocycles. The squares for $p$
are `PlaceDescent.square`. Thus `descentCentralLift` applies with the
actual localizations `PlaceDescent.restriction` and the Hasse implication
`PlaceDescent.neutral_of_places`. The local subsets remain parameters,
so no identification of a particular family of orbital tests with these
subsets is assumed beyond the stated boundary condition.
