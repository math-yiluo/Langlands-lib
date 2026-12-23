# Local presentations of the difference torsor

The product morphism in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§4.15, pp. 84–85, combines local modifications and a global Picard factor.
The following description of its arrows is derived from patching. It keeps
track of automorphisms of global torsors.

## A frame as a class of presentations

Let $e$ identify a category of global objects with patches, let $j$ be
restriction to the open and let $A$ be an object on the open. The category
on the open is a groupoid. For a tuple $L$ of local modifications of $A$,
write $G(L)$ for its gluing and $u_L:jG(L)\simeq A$ for `glueFrame`.
`framedGlue` sends $L$ to $G(L)$ with frame $u_L^{-1}$. Naturality follows
from the counit of $e$. Applying $e$ to this framed functor gives `assemble`
up to the counit isomorphism, so `framedGlue` is an equivalence.

A `Presentation` of $Y$ consists of $L$ and $b:G(L)\simeq Y$. Its frame is
$j(b)u_L^{-1}$. Two presentations are related if a map $f:L\to L'$ satisfies
$b'G(f)=b$. Such a map preserves the frame. Conversely, equality of frames
makes $(b')^{-1}b$ an arrow of framed objects, so fullness supplies $f$.
Every frame occurs by essential surjectivity. `Presentation.frameEquiv`
therefore identifies the quotient by this relation with arrows $jY\to A$
by taking the inverse frame.

## Arrows between products

Take the perfect field, smooth separated curve, test algebra, finite marks
with coordinates, parameter, reference pair, group hypotheses and open
orbit of `DiscOrbit`. Fix a contracted product $D$ of $(B')^{-1}$ and $B$.
Here $Y=D.Q$ and $A$ is the open restriction of the unit Picard torsor.
`LocalClasses` uses the local Picard factors and comparisons to $Y$.
`DiagonalHom` pairs such a class with an arrow to $N$ from the modification
obtained by translating $M$ by $Y$ with the indicated open trivialization.
`diagonalHomEquiv` reindexes `productHomEquiv` by `localFrame`. This gives
all arrows from the image of $(M,B)$ to that of $(N,B')$.

This computation normalizes translation to the chosen global difference.
It does not compare that translation with an independently defined local
action or identify a reduced quotient stack.
