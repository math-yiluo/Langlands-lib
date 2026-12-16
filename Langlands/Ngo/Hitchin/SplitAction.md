# The semidirect product action over a splitting cover

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math.
IHÉS 111 (2010), §4.10, p. 71 and §5.4.2, p. 95, uses the action of the
semidirect product of the Weyl group and the geometric outer image on the
product of the cameral curve with the splitting cover. This module gives
the construction over a general base $S$.

Let $H$ be a group scheme acting on $Y$ over $S$. For a scheme $P$ over
$S$ and an action $\varphi:D\to\operatorname{Aut}(W)$, `DeckSections`
consists of a left deck action of $D$ on $P$ and a homomorphism
$c:W\to H(P)$ such that $c(\varphi(d)w)(dp)=c(w)(p)$. Here $p$ denotes a
test point of $P$. For a right torsor we use $dp=p\cdot d^{-1}$. In the
application $H$ is the twisted Weyl group, $P$ the splitting cover and $c$
the sections obtained from its tautological frame. `pullback` transports
both maps and their identity by the pullback functor.

On $Y\times_S P$ the left action `DeckSections.action` is given by

$$ (w,d)(y,p)=(c(w)(dp)\,y,dp). $$

The second projection respects the deck action. For the first projection,
composition with $(w',d')$ applied first gives the two factors
$c(w)(dd'p)$ and $c(w')(d'p)$. The change of frame identity turns the
second into $c(\varphi(d)w')(dd'p)$. This proves the multiplication law
for $W\rtimes_\varphi D$, and applying it to inverse elements gives
inverse morphisms. `action_naturality` checks both projections to prove
that a morphism equivariant for $H$ stays equivariant on taking products
with $P$.

For two points over the same test scheme, `action_simplyTransitive` first
finds the unique deck transformation between their second coordinates.
It then uses simple transitivity of the $H$-action and bijectivity of the
coordinates at the destination frame to find the unique Weyl element.
These hypotheses are fibrewise. The fixed point conclusion
`right_eq_one_of_fixed` needs only freeness of the deck action and follows
by the second projection.
