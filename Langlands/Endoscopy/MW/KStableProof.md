# Stable classes from the corrected Galois differences

`Langlands.Endoscopy.MW.kStable` proves `KStableStatement`. The argument uses
the Galois criterion (st1) in Mœglin and Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, I.4.4 and the conventions of I.4.6–7,
pp. 81–86, with the frame of I.1.11.

Write $g\cdot x=gx\theta(g)^{-1}$, $P_{ij}=\widetilde\phi_{ij}$ and let
$u_{ij}$ denote the projected cocycle. Every element of $I_x$ fixes $x$.
For the neutral generators this follows by evaluating their centralizing
families at the second section. Central fixed generators act trivially by
their defining equations. This property passes to the generated subgroup.
The proof transports $I_x$ under twisted conjugation, Galois action and the
frame. It transports connected test families in each case. For Galois action
one changes the base map of the test by the inverse automorphism and
precomposes its two sections with the given automorphism. For the central
part one uses preservation of centers under group isomorphisms together
with the fact that a central element fixing a twisted point is fixed by the
automorphism.

For $p$ in component $k$ and $q$ in component $j$ let $P_{jk}p=y\cdot q$.
Set $D_{jk}(y)=y\sigma(y)^{-1}u_{jk}(\sigma)^{-1}$. The frame relations give
$$
 D_{ik}(\phi_{ij}(y)z)=
 \phi_{ij}(y)D_{ij}(z)\phi_{ij}(y)^{-1}\phi_{ij}(D_{jk}(y)).
$$
Each factor on the right belongs to $I_{P_{ik}p}$ for successive stable
witnesses, by transport of the subgroups. This proves transitivity. Taking
$i=k$ and $z=\phi_{kj}(y)^{-1}$ gives the inverse witness, since the left
side is then $1$. The diagonal cocycle is trivial by composition of frames,
and diagonal space transport is the identity. This gives reflexivity and
the single-component formula. The same composition and inversion work for
geometric conjugacy with the Galois condition omitted.

Finally $a=P_{ij}p$ for $p$ in component $j$ satisfies
$a=u_{ij}(\sigma)\cdot\sigma(a)$. If $D_{ij}(y)$ fixes $a$, then
$y^{-1}\cdot a$ is Galois fixed. The proof uses
`GaloisPoint.mem_range_extend_iff_algebraic` and injectivity of extension
to descend this point uniquely. For $l\in I_a$ and $r$ rational,
$$
 D_{ij}(lyr)=lD_{ij}(y)(u_{ij}(\sigma)\sigma(l)u_{ij}(\sigma)^{-1})^{-1}.
$$
The last factor lies in $I_a$ by Galois and conjugation transport. This
proves invariance of the set of witnesses under the double coset relation.
The corresponding point changes by the action of $r^{-1}$. The subgroup
laws give the three equivalence axioms for the double coset relation.
