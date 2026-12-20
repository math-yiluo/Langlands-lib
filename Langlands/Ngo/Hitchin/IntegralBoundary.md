# From integral loops to the global inertia condition

This is a comparison for the proof of Ngô, *Le lemme fondamental pour les
algèbres de Lie*, Proposition 4.10.3 (published version, pp. 72–73). It
explains which local and neutral computations suffice for the full Picard
formula.

## Local inputs

For a smooth affine group $G$ on the disc and a homomorphism $v$ from loops
of $G$ to inertia coinvariants of the cocharacter lattice, `HasIntegralBoundary`
asks for groups $B,C$, an exact sequence
$$
\pi_0(G_s)(k)\xrightarrow{\delta}B\xrightarrow{p}C\to 1,
$$
using the rational component quotient on the left, and an isomorphism $e$
from $B$ to the coinvariants. It requires $e\delta(\bar a)=v(a|_{k((t))})$
for every section $a$, and the local dual description `RealizesPicardDual`
for $p,e$ with a centre torsion identification. The field universe of the
dual description is independent of the residue field universe.

`hasIntegralBoundary_of_sequence` obtains these data from
`Local.HasPicardDualSequence`, with $v=f\circ l$ the given composite on
loops. It uses the component groups of the two local Picard functors, the
projection of the special fibre boundary to components, and the induced map
on components. No lifting of an arbitrary geometric point through the
neutral inclusion on the whole disc is needed.

## Comparison on a curve

Let $i:J\to K$ be a neutral inclusion into a smooth affine commutative group
scheme on a geometrically connected smooth curve over an algebraically closed
field. Assume local finite type and that the underlying curve is irreducible
and noetherian. Fix an exceptional support $D$ and a coordinate disc $d$ at
one of its points. For $G=d^*K$, `Disc.ComputesLoopClasses` says that if a
global $J$-torsor is a modification with loop $x$, its class is $q(n)$ for
every cocharacter $n$ lifting $v(i(x))$.

Given this hypothesis, `Disc.boundary_eq` compares the local and global
boundaries. For a special fibre component $t$, apply `Disc.realize` to its
label. The section obtained reduces to $t$ by injectivity of the label map.
The section formula then identifies the image of its lifted loop with
$e\delta(t)$. The global class formula computes the class of the resulting
modification and hence the global boundary on that label.

`NeutralKernel.Support.dualImage_of_loops` applies this argument to a family
of branches covering the support, whose Weyl inertia images generate the
specified inertia subgroup. Given the local inputs at all branches, an
isomorphism of the neutral Picard components with the global monodromy
coinvariants and the loop class formulas for that isomorphism,
`cameralDualImage` gives a surjection from cocharacters onto the full Picard
components. The image on dual points over an algebraically closed coefficient
field is the monodromy fixed locus subject to the inertia reflection
condition. The neutral computation and the determination of the inertia
generators remain hypotheses.
