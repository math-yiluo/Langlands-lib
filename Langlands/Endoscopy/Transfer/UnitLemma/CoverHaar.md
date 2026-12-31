# Unramified Haar measure on the simply connected derived cover

`CoverHaarStatement` isolates the measure comparison in J.-L. Waldspurger,
*L'endoscopie tordue n'est pas si tordue. Intégrales orbitales* (2006),
§5.4, pp. 60–61, (1)–(2). Here $G$ plays the role of the connected
centralizer $H_\epsilon$ and $H$ that of its simply connected derived cover.

Let $F$ be a nonarchimedean local field of characteristic zero with residue
field $k$ of order $q$. Take affine, locally finite type groups $G,H$ over
$F$ and a simply connected derived cover $H\to D\to G$. Give $G,H$
reductive models $M,N$ with a morphism extending the composite, with
$N(\mathcal O_F)$ the inverse image of $M(\mathcal O_F)$. Assume
`WaldspurgerGroupBound F G`.

There exists a `CoverReduction` for these data. For **every** such reduction,
write $Z$ for its central torus, $O$ for its reductive model, and $g,z,h$
for the respective counts of $k$-points of the special fibres of $M,O,N$.
Then $g=zh$ and the following equality holds in the rationals, with $d_J$
the Lie dimension of $J$ over $F$.

$$
\frac{q^{d_G}}{g}=\frac{q^{d_Z}}{z}\frac{q^{d_H}}{h}.
$$

Write $dm,do,dn$ for the respective Haar measures giving mass one to
the three integral subgroups. For any Haar measure $dh$ on $H(F)$, the
product $do\times dh$ matches $dm$ under $Z(F)\times H(F)\to G(F)$
if and only if $dh=dn$. Here `MatchesHaar` compares masses on a compact
open subgroup on which the map is injective with open image.

This formulation uses local transport under the central product. The
numerical identity is (2), from dimension additivity and the residue
isogeny count. For the group normalization in (1), the first congruence
subgroups supply a compact open chart whose masses are determined by the
same counts. This gives a group formulation independent of a choice of
exponential chart. The comparison does not assert surjectivity on rational
points or identify measures on the stabilizer tori of individual orbits.
