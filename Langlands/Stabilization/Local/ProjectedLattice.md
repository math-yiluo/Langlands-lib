# The logarithmic lattice in Levi coordinates

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VIII.1.1–2, printed pp. 935–937 (PDF pp. 375–377), uses
$\mathcal A_{\widetilde M,F}$ as the translation lattice of the
affine height space and takes its dual periods. VIII.1.3, printed
p. 940 (PDF p. 380), uses finiteness of the image of compact support
in height coordinates. The source is
`moeglin-waldspurger-2016-twisted-stabilization-2`,
SHA-256 `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.

`projectedHeight` is the projection of `Endoscopy.localHeight` on
rational points of $M$, with values in a real vector space. For the
projection of `Endoscopy.Weighted.TwistedHeightData`, this is its
`leviHeight` in additive notation. The image is the group of
translations in these coordinates.

`ProjectedLatticeStatement` takes a root realization `Rr`, a morphism
$f:A\to A_0$ of commutative group schemes and a morphism $f_M:A\to M$.
For a twisted Levi these are the two morphisms from its fixed split
central torus. Write $a$ for `Rr.subtorusSpace f`, spanned by the
cocharacter vectors. Suppose the characters fixed on rational points by
the given automorphism separate points of $a$ via continuous linear
forms, their evaluations agree with the projection, and
`Rr.RealizesPairing` holds. These are explicit coordinate hypotheses.
The statement does not construct the root realization or the torus.

The projected height $H$ is invariant under the twist. For a cocharacter
$\nu$ of $A$ and the uniformizer $\varpi$ of `CocharacterUniformizer`,

$$
H(f_M(\nu(\varpi)))=-(\log q)\,\mathrm{vector}(f\circ\nu),
$$

where $q$ is the residue cardinality. The image of $H$ is discrete
and satisfies `Spectral.FullLattice` in $a$. Thus it admits a generating
integral basis which is also a real basis of $a$. The function $H$ is
locally constant and takes only finitely many values on each compact
subset of $M(F)$. The argument applies over any nonarchimedean local
field for which the displayed hypotheses hold.
