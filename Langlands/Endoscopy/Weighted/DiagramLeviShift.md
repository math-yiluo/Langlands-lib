# The central translation in the inner Levi

In §5.4, p. 152 of Waldspurger, *À propos du lemme fondamental pondéré
tordu*, the argument of the exponential in $\phi(y,X)$ contains a
central term as well as the variable $X$. The translation is described
for the unweighted setting in *L’endoscopie tordue n’est pas si tordue*,
manuscript §3.8, p. 36. Here the covering group is the inverse image of
the Levi in the ambient cover, as in the remark at the end of §5.2,
p. 148 of the weighted paper.

Fix the ambient barred group `g`, a rational inner Levi `n` and its
preimage `p` for one $y$. In `DiagramShiftData`, `inner` goes from
the cocharacters of the barred torus to those of the Levi torus. Thus
it has the direction of $\bar\psi[y]^{-1}$. It carries the ambient
central lattice into the central lattice of the Levi, equivariantly
there for the star actions. The map from the torus of `p` to that of `n`
is induced by the Levi covering map `f` and agrees with the ambient
cocharacter map through the two inner identifications. Each Levi root
comes from its specified ambient root.

Take coordinates $(u,v,w)$ for the simply connected and central
components of the barred endoscopic parameter and the ambient central
component, respectively. Assume that their sum in the ambient torus is
regular, that $w$ represents the rational central element $X_Z^*$, and
that the barred endoscopic class $U$ has a rational point.
`DiagramLeviShiftStatement` asserts regularity in `n`, a unique rational
central term $Z$ transported from $X_Z^*$, and a bijection

$$
  X\longmapsto df(X)+Z
  \quad\text{from } I.\mathrm{classOf}(U)
  \text{ onto } \mathcal C_n(D.\mathrm{point}(u,v,w)).
$$

The target is the rational locus of the transported full toral point.
It is a single stable class if nonempty. The statement also gives a
unique linear action of the full rational Levi on the covering Lie
algebra for which the translated map intertwines conjugation.

The comparison is derived by restricting ambient roots, using that the
central coordinate is determined by characters and descends through the
equivariant lattice map, and applying the rational image formula of
`DiagramLeviCoverStatement` to the class in `DiagramInnerClassStatement`.
Translation by a rational central element preserves equivariance. The
construction is conditional on the indicated torus and group data and
does not take an exponential or assert a matching criterion.
