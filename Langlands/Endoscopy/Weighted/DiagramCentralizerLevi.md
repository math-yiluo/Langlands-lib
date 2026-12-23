# The standard Levi of the barred centralizer

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.2,
pp. 147–150, places $\bar M$ in the standard parabolic of $\bar G$
coming from $P_0$. The convention on p. 148 makes $\bar M_{\rm sc}$
the inverse image of $\bar M$ in $\bar G_{\rm SC}$. This matters for
the torus of the endoscopic datum and for the further restriction to
$\bar R_{\rm sc}$ on p. 150.

`DiagramCentralizerLeviStatement` gives a conditional construction of
these first two Levis in characteristic zero over a field with a chosen
algebraic closure. In the notation of `DiagramLieData`, `g` describes
$\bar G$ and `h` describes $\bar H$. The additional `v` describes
$\bar G_{\rm SC}$. Both ambient groups must have rational chambers.
`DiagramLeviPosition` supplies the ambient covering homomorphism with
its based root identification and the cocharacter lattice identification
`e` upstairs. It also supplies a dominant star-fixed direction `ν`.
This cocharacter cuts out the standard face and is distinct in meaning
from the torus element in the expression for the semisimple part of
a diagram. The barred roots must vanish on the image of this direction,
their coroots must have the indicated ambient images, and the Weyl
corrections relating the pinned actions on characters must belong to
the Weyl subgroup of the zero face.

The conclusion produces rational standard faces `P` upstairs and `N`
downstairs, with the inner data `I` for the barred endoscopic roots and
the shift data `S` between the faces. The restricted map preserves the
simple root indices in both directions and carries the coroots to the
corresponding coroots. Its square commutes and the subgroup upstairs is
the full inverse image as a subgroup functor. The final equalities fix
the two cocharacter identifications, character pullback, and embeddings
of root indices in ambient coordinates.

Two steps are proved here. `diagramAmbientPull_pair` computes pullback
by duality, so `DiagramLeviPosition.root` follows by pairing the two
characters against every cocharacter and using the ambient root formula.
For compatible cocharacters, `DiagramLeviPosition.restrict` factors the
ambient map through the derived subgroup. Pullback of a torus centralizer
along the central isogeny gives the centralizer upstairs. Representability
of the centralizer downstairs then gives the unique restricted morphism
and the data witnessing that it is an ambient Levi cover.
