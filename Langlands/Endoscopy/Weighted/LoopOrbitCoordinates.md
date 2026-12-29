# Principal orbits in a loop presentation

`LoopPresentation` abstracts the description of objects and arrows in
`Ngo.Hitchin.DiscProduct.loopPresentation`. A category $T$ is covered up to
isomorphism by pairs $(x,c)$ of local data in $X$ and global torsors in $B$.
For each pair of such objects the arrows from $(x,c)$ to $(y,d)$ are indexed
bijectively by loops $z\in Z$ carrying $x$ to $y$ together with an element
of `Change z c d`. In the geometric example the latter is an isomorphism
from the glued loop torsor to $d^{-1}c$.

Fix a property of objects of $T$ defining a full subcategory. In
`LoopPresentation.Coordinates`, a group $P$ acts on a set $M$ of retained
points. The marked and away coordinates embed $M$ in $X\times A$ with
image exactly the pairs $(x,a)$ for which $(x,\operatorname{torsor}(a))$
satisfies the property. Each $p\in P$ acts on the marked coordinates by
its loop label and on $A$ by its shift. For every $z,a,b$ one assumes a
bijection between elements of $P$ with label $z$ shifting $a$ to $b$ and
the changes from $\operatorname{torsor}(a)$ to $\operatorname{torsor}(b)$
over $z$. One also assumes that any global torsor admits a change over
some loop to a torsor coming from $A$.

`homEquiv` groups the arrows of the action category by their loop labels.
The two coordinate equations characterize an arrow because the coordinates
separate points. Applying the assumed bijections and fullness gives a
bijection on each Hom set. This argument requires no assertion about
composition of the chosen bijections.

Suppose $T$ is a groupoid and the property is closed under isomorphisms.
`covers` starts with a pair representing a retained object and applies the
change of global torsor, moving the marked coordinates by the same loop.
The new pair still satisfies the property, so it comes from $M$. Thus
`coarse` transfers a surjective parametrization of isomorphism classes
with finite endomorphism sets from the full subcategory to the action
groupoid. Existence of an isomorphism is detected by a nonempty Hom set,
and finiteness transfers along the endomorphism bijection.
