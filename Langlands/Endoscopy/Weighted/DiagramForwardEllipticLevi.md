# The elliptic Levi in a centralizer diagram with the forward Weyl action

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.2,
pp. 148–150, replaces the endoscopic identification up to conjugacy
so that the centralizer of the connected fixed dual centre is standard.
`DiagramForwardEllipticLeviStatement` describes the restriction on the side
of the ambient simply connected cover, using the integral lattices of
the groups. In the notation of (1) on p. 150, $p$ is
$\bar M_{\mathrm{sc}}$, $h$ is $\bar H$, and $r$ is
$\bar R_{\mathrm{sc}}$. The subscript refers to the covering group
of the ambient derived group.

Take an algebraic closure $K/F$ in characteristic zero, a diagram
`L`, a comparison `I` with $p$, and a Galois-stable chamber of $p$.
The conclusion asks for a quasi-split group $r$ over $F$ and a
`DiagramForwardEllipticFace`. Its dominant invariant cocharacter defines
the rational inclusion $r\to p$ of `DiagramStandardFace`. Its Weyl
element acts on `I.inner` on the left. Since `coweightEquiv` is the
transpose of the character action, this left action on cocharacters
is `w.val.coweightEquiv.symm`. The pullback of characters
uses the inverse Weyl element. The endoscopic roots move by the
forward permutation, while the comparison with the original ambient
roots uses the inverse permutation. By contrast, the `inner` field of
[`DiagramEllipticFace`](DiagramEllipticLevi.md) uses `w.val.coweightEquiv`
itself on cocharacters.

The coroots annihilating the transported fixed dual cocharacters
index exactly the roots of $r$. Under the restricted identification
the two fixed central cocharacter lattices agree. This expresses
ellipticity on connected fixed centres. The restricted comparison
`small` also supplies Weyl corrections in $r$ itself. This statement
concerns the torus comparison and the rational Levi. It does not
construct an integral change of a matching diagram.
