# A fixed lift in the identity component of the torus

`tripletCentre` proves `TripletCentreStatement`, [the central
inclusion](TripletCentre.md) used in Mœglin–Waldspurger, *Stabilisation
de la formule des traces tordue*, vol. 2, VI.6.5, p. 710. A torus point
fixed modulo the dual centre is lifted, along an explicit curve through
the identity, to a point fixed by the relevant finite stabilizer; the
lift lies in the endoscopic Levi dual group and the quotient lies in the
fixed ambient centre.

Write $t$ for the torus point representing an element of the fixed Levi
centre whose image is an automorphism of the ambient datum. Let $K$ be
the subgroup of the finite acting group preserving the values of $t$ on
all coroots. The Levi lifts show that every $\gamma(w)$ fixes $t$ itself.
For the ambient twisted element $\widetilde s$ (`D.s`), the automorphism
relation $x\widetilde s x^{-1}=z\widetilde s$ for $x=ι(e(t))$ gives $x(\widetilde s x\widetilde s^{-1})^{-1}=z$ in the
ambient centre. By the torus coordinates this says that
$t\theta(t)^{-1}$ annihilates every coroot. Thus $K$ contains both the
image of $\gamma$ and $\theta$.

For each simple coroot $r$ prescribe the complex number
$\log(t(r))/|K|$, with the principal logarithm. The simple coroots are
independent over the integers, so the assignment defines an additive map
on their span; divisibility (hence injectivity) of the additive group of
$\mathbb C$ extends it to an additive map on the full cocharacter
lattice. Sum the translates of this map over $K$ to get $f$. Reindexing
the sum proves invariance. Since $K$ permutes the simple coroots and
preserves the values of $t$ there, $f(r)=\log(t(r))$ for each such $r$.
Only individual nonzero character values enter the logarithms.

The curve $c(s)(y)=\exp(s f(y))$ for $s\in\mathbb C$ is continuous in
the evaluation topology and fixed pointwise by $K$. It starts at $1$
when $s=0$. At $s=1$, the ratio $c(1)^{-1}t$ annihilates the simple
coroots, and hence every coroot by the integral span property of a base.
The ratio is fixed by every $\gamma(w)$, since both $t$ and $c(1)$ are,
so its image belongs to `fixedG L` by the action of ambient lifts on the
centre.

The image of $e\circ c$ is preconnected and contains the identity. It
lies in the centralizer of the Levi twisted element in the Levi dual
group by the action of $\theta$. Thus `E.dual_eq` places $e(c(1))$ in
`E.dual`. Multiplying its image under $ι$ by the image of the ratio
recovers $x$. This gives the explicit factorization and the inclusion
in the join.
