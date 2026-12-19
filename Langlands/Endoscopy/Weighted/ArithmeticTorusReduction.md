# Reduction of the arithmetic torus class to norm-zero cocycles

`ArithmeticComparison.reduce` reduces `ArithmeticTorusClassStatement` to
one evaluation on a specified family of cocycles. The hypothesis concerns a
finite Galois splitting field $E/F$ of degree greater than one inside the
separable closure, a cocycle representing the finite fundamental class and
a cocharacter $x$ of norm zero. The absolute cocycle is obtained from
`Tate.normZeroCochain` by evaluation on the torus, restriction of Galois
elements and extension of points. It suffices to trivialize this cocycle on
inertia and find one unramified value whose Kottwitz image in full
coinvariants is represented by the extension of $x$.

## A splitting field and a finite representative

`splitting` takes the compositum of a finite Galois splitting field and a
quadratic unramified extension. Splitting persists under base change and
the quadratic subfield ensures the required lower bound on the degree.

`finite_lift` follows the finite tensor description in
`Endoscopy.LocalDuality.FiniteTorusProof`, keeping track of the particular
cocharacter and cocycle. Write $D$ for the cocharacter lattice over $E$.
The splitting isomorphism `torusSplitting` lifts the given locally constant
class to first cohomology of the tensor product of the field units with
$D$. By `localTateClass` the finite fundamental class is a Tate class.
The isomorphism of `finiteTensor` thus writes the tensor class as the image
of a torsion coinvariant $\xi$ of $D$. Choose $x$ representing $\xi$.
The defining law of this isomorphism gives norm zero for $x$ and a tensor
cocycle with precisely the required cochain. The law of `torusSplitting`
evaluates it to a locally constant cocycle in the original class.

## Identifying the full coinvariant

The auxiliary lemma `compare_classes` concerns an equivariant additive map
of lattices along a surjection of acting groups. It first factors the map
through coinvariants. The image of a torsion class remains torsion, and
`componentDuality` expresses all complex characters of the target torsion
group by restriction from fixed dual points. Pulling back each such point
along the lattice map gives a fixed point for the source because the group
map is surjective. Characters of the finite abelian torsion group separate
its elements, so agreement on these evaluations proves equality.

Here the group map is restriction to $E$ and the lattice map is
`cocharacterLattice.towerExtension`. The lattice over the separable closure
is finitely generated since the torus splits there. For any fixed dual
point and its pullback, `exponentialCup` computes the cup of the tensor
cocycle with an exponential boundary. Its normalization is the invariant
$1/[E:F]$ modulo the integers. This supplies `HasTorusValue` for the
original class, with value the pullback character on $\xi$. The law
`IsTorusClassMap` gives the other side of the required evaluation for
every allowed class map. Hence the extended $x$ represents its value.

## Returning to arbitrary choices

`transfer` unpacks equality of locally constant cohomology classes. If the
finite construction gives $c(s)=a^{-1}z(s)s(a)$ and $b$ trivializes $c$
on inertia, then $ab$ trivializes $z$ and gives the same modified value.
Applying the evaluation hypothesis and this identity supplies one
trivialization for every locally constant cocycle. Finally,
`change_trivialization` from `ArithmeticTorusRepresentative` supplies a
representative for any other trivialization and identifies every resulting
full coinvariant with the one already computed.
