# Integral evaluation and the inertia orbit

Use the pointed monodromy convention of Ngô, *Le lemme fondamental pour les
algèbres de Lie*, (3.7.3), p. 47, and the normalization with Weyl action on
p. 49. Write $I$ for the absolute Galois group of $F=K((t))$ and $\pi:I\to W$
for the orbit homomorphism. Let $L$ be the fixed field of its kernel and $D$
the integral closure of $R=K[[t]]$ in $L$. This module treats a general action
on an $R$-algebra $C$ with the indicated finite-dimensional generic fibre
and pointed evaluation in the chosen separable closure of $F$.

In `integral_orbit`, equivariance makes every value of evaluation fixed
by $\ker\pi$, so evaluation restricts to the finite Galois field $L$.
Restriction $I\to\operatorname{Gal}(L/F)$ is surjective
by normality of the separable closure. Apply pointed orbit descent to the
generic algebra $A=F\otimes_R C$. Given an equivariant tuple in $D$, first
regard it as an $L$-valued tuple to get a unique element of $A$. Each
coordinate is integral, so the integrality criterion places this element
in the integral closure $B$ of $R$ in $A$. Uniqueness in $B$ follows from
uniqueness in $A$. Here the action on functions yields left multiplication
by $\pi(\sigma)$ on the indices of a tuple.

For each $d\in D$, form the tuple supported on $\pi(I)$ with value
$\sigma(d)$ at $\pi(\sigma)$. Two choices differ by an element of the kernel
which fixes $d$. The tuple is equivariant and realizes $d$ at the identity,
so the evaluation $r:B\to D$ is surjective.

In `residue_orbit`, let $s:D\to K$ be the unique point obtained in tame
coordinates. Each restricted inertia automorphism preserves $s$ by uniqueness,
so the image of inertia fixes $s\circ r$. The supported tuple for $d=1$
separates this point from every translate outside that image. Every translate
of $r$ is surjective since the action is invertible. When these maps jointly
separate elements of $B$, `residue_of_quotients` shows that every residue map
is the composite of one of them with $s$. In `orbit`, uniqueness for the
zero tuple gives the required joint separation.
