# The residual local quotient on field points

In the proof of Proposition 4.15.1 of Ngô, *Le lemme fondamental pour
les algèbres de Lie*, Publ. Math. IHÉS 111 (2010), pp. 85–86, the same
lattice is divided out of the local Picard and Springer factors. This
module derives the point data used in `ResidualLattice` for a scheme
presentation with the extra rigidification of `RigidifiedResidual`.

Let $K$ be algebraically closed. Take `LatticeReduction` data over $K$
with discrete subgroup $\Lambda\to G$ and quotient maps $q:G\to Q$
and $r:X\to Y$. For a group scheme homomorphism $f:G\to E$,
`kills_lattice` promotes triviality on $\Lambda(K)$ to triviality on
$\Lambda$. Indeed, the source is étale, hence reduced and locally of
finite type, and `fieldSeparated` gives separatedness of $E$. Thus
`hom_ext_rationalPoints` applies to the restriction of $f$ and the
constant unit map.

For `product`, $E$ is the group of a `RigidifiedRepresentation` for a
parameter over $K$ and a point of its curve, with smooth commutative
coefficient group. The residual action on $Y$ and the descended map
$Q\to E$ come from `LatticeReduction`. The changes of frame and the
framed group come from `RigidifiedRepresentation.residualProduct`.
Triviality must hold with the frame included.

Given a group $L$ acting on $A$, a group isomorphism $e:L\simeq G(K)$
and an equivariant bijection $i:A\simeq X(K)$, `localQuotient` uses
$q\circ e$ and $r\circ i$. Assume the restricted action of $\Lambda(K)$
on $X(K)$ is free. Both maps are surjective by the lifting results in
`LatticeReduction`, and `reduce_act` gives equivariance. For equal
reductions `reduce_eq` produces a lattice translator. Lift its image
through $e$ and use `kernel_iff` to see that it belongs to the kernel.
Conversely any element of the kernel fixing a point comes from the
lattice, so freeness and injectivity of $e$ give the identity.

`localQuotient_glue` computes the framed gluing point by `project_glue`.
`localQuotient_gluing` transports a given comparison with any family of
Picard torsors indexed by $L$ along this equality after forgetting the
frame. For loop coordinates one needs the corresponding equivariant
identifications and the comparison with the geometric gluing of loops.
The construction presupposes the represented quotients and the original
framed homomorphism. It makes no assertion of properness or of an
equivalence of stacks.
