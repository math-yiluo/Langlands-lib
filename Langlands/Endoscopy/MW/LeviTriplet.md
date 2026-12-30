# Restriction of the central Weil class to a Levi

In *Stabilisation de la formule des traces tordue I*, I.3.2, p. 58,
Mœglin and Waldspurger define $\mathbf a_M$ as the image of
$\mathbf a$ in $H^1(W_F,Z(\widehat M))$ and state injectivity in (2).
`LeviTripletStatement` gives this construction for a fixed `LeviChart`.
It works over a characteristic-zero field with any group $W$ carrying a
topology and a continuous homomorphism to the absolute Galois group.
The two maximal tori and their inclusions are defined over the ground
field. Chambers and root vectors may be geometric.

For a triplet $T$ and a rational Levi space $A$, the chart identifies
cocharacters by `p.push d q` from Levi to ambient coordinates. Precomposition
by this identification on each dual torus value gives an injective
homomorphism $r$ on continuous central cocycles. The matrices of $r(a)$
in the Levi chart agree with those of $a$ in the ambient chart at every
$w\in W$. The induced homomorphism $h$ of central Weil cohomology groups
is injective and takes the class of $a$ to the class of $r(a)$.

There is a triplet for the Levi group with automorphism `A.origin.actM`
and class $h(\mathbf a)$. A restricted cocycle $r(a)$ represents this
class exactly when $a$ represents $\mathbf a$. This independence of the
cocycle representative is for the given chart. Comparison across choices
of parabolic or pinning is a separate question.
