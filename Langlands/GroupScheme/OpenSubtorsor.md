# Open subtorsors along an open subgroup

Let $j\colon J\to K$ be a homomorphism of group schemes over a scheme $S$ whose
underlying morphism is an open immersion, and let $Q$ be an fppf torsor under $K$.
This module constructs, from an open subset $W$ of the total space of $Q$, an fppf
torsor under $J$ whose total space is the open subscheme $W$, together with its
inclusion into $Q$ as a map of torsors along $j$ (`Along j`). It also records two
facts about maps of torsors along such a $j$: they are monomorphisms, and one factors
through another that is an open immersion as soon as its image is contained in the
image of the other.

No affineness, quasi-compactness, smoothness or commutativity assumption is made.

## The criterion

`FppfTorsor.exists_openSubtorsor` assumes:

- `hW`: for every test $T$ over $S$, every point $x\colon T\to Q$ with image in $W$
  and every $g\colon T\to K$, the translate $g\cdot x$ has image in $W$ if and only
  if $g$ has image in the image of $j$;
- `hsurj`: the composite $W\to Q\to S$ is surjective.

It concludes that there are a $J$-torsor $P$ and a map $f\colon P\to Q$ along $j$
whose underlying morphism is an open immersion with image exactly $W$.

The first hypothesis says that $W$ is stable under translation by $J$, and that two
points of $W$ on a common test differ by a point of $J$. The second says that $W$
meets every fibre of $Q\to S$.

## Construction

`openOver Q W` is the open subscheme $W$ over $S$ and `openι Q W` its inclusion into
$Q$. A point of $Q$ with image in $W$ factors through `openι` (`openLift`), and a
point of $K$ with image in the image of $j$ factors through $j$ (`subgroupLift`).
Both factorizations are unique, because open immersions are monomorphisms.

`openAction` defines an action of $J$ on the functor of points of $W$. A point $g$ of
$J$ sends $x$ to the factorization through $W$ of $j(g)\cdot x$. By `hW` this
translate lies in $W$. The unit, associativity and naturality laws follow from those
of $Q$ after composing with the inclusion. Simple transitivity holds as follows.
Two points $x, y$ of $W$ differ in $Q$ by a unique point $h$ of $K$. Since
$h\cdot x=y$ lies in $W$, the hypothesis `hW` puts $h$ in the image of $j$, and
$h$ lifts to $J$. Uniqueness of the lift follows by cancelling $j$.

The open subscheme represents its own functor of points (`openRepresents`). Its
structure morphism is flat and locally of finite presentation, as the composite of
an open immersion with the structure morphism of $Q$. It is surjective by `hsurj`.
The Library's `PresheafTorsor.Action.realize` therefore turns `openAction` into an
fppf torsor `openTorsor` with total space $W$. Its scheme action agrees with
`openAction` on points (`openTorsor_smul`), so the inclusion is a map of torsors along
$j$ (`openAlong`).

## Comparing maps along `j`

`FppfTorsor.Along.mono_hom`: a map $f\colon P\to Q$ of torsors along $j$ is a
monomorphism. Indeed, if $f(x)=f(g\cdot x)=j(g)\cdot f(x)$, simple transitivity in
$Q$ gives $j(g)=1$, hence $g=1$.

`FppfTorsor.Along.exists_hom_of_range_subset`: let $f\colon P\to Q$ and
$f'\colon P'\to Q$ be maps along $j$, with $f'$ an open immersion and the image of
$f$ contained in that of $f'$. Then there is a morphism of $J$-torsors
$e\colon P\to P'$ with $f'\circ e=f$. The factorization $\psi$ of $f$ through the
open immersion $f'$ is $J$-equivariant, which one checks after composing with the
monomorphism $f'$. The Library's `pointsMapEquiv` identifies equivariant maps of
functors of points with morphisms of torsors, so $\psi$ underlies a morphism of
torsors.
