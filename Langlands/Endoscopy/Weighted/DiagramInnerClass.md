# The possibly empty Lie class on an inner form

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4,
p. 152, uses the endoscopic datum of §5.2, p. 148, on each inner
form indexed by $y$. The subscript $\mathrm{sc}$ on the Levi refers
to the ambient group $G_{y\eta y^{-1}}$. Thus `p` models the
inverse image of $M_{y\eta y^{-1}}$ in the simply connected
cover of the derived group of $G_{y\eta y^{-1}}$. Its torus has the
rank of that cover, and `p` can have a positive dimensional centre.

`DiagramInnerData` takes the torus comparison of the endoscopic
datum and the inner twist as input. The map `inner` transports
cocharacters from the barred ambient cover. Composing it with
`L.C.h` gives the cocharacter map from the barred endoscopic group
`h`. Its transpose `pull` is the map on characters. The identified
roots and coroots of `h` give a subsystem of those of `p`, whose
roots in turn come from the barred ambient group `g` by restriction.
The star actions on characters agree up to a Weyl element of `p`.

`point` evaluates a toral Lie element on `pull`.
`classOf U` consists of rational elements of the Lie algebra of `p`
conjugate over the algebraic closure to a transported toral point
whose original geometric class meets $U$.

`DiagramInnerClassStatement` says that transport respects full Weyl
orbits and Galois invariance of orbits. It also asserts the following
for barred coordinates $(u,v)$ regular in the ambient group after
adding an ambient central term $w$.

* The transported point agrees with the scalar extension of the
  cocharacter comparison. Both the transported and the original
  barred endoscopic points are regular in their groups.
* If the original point represents a nonempty rational stable class
  $U$, the transported orbit is Galois invariant. The set `classOf U`
  is exactly the rational locus of this orbit. It is nonempty when
  `p` is quasi-split. In general, any one of its elements determines
  it by geometric conjugacy.

This is the toral part of the transfer in Waldspurger, *Endoscopie
tordue*, manuscript §3.8, p. 36. The root and coroot comparisons
identify the generating reflections. Ambient regularity restricts
to the Levi since the central term is killed by every ambient root.
The rational-locus formulation allows the empty class of §5.4
without having to choose a rational base point.
