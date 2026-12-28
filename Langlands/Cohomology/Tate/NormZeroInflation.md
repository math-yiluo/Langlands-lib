# Inflation of norm-zero tensor cocycles

`InflateNormZeroStatement` compares the norm-zero tensor cocycles of
`Langlands.Tate.normZeroCochain` along a surjection of finite groups. It is
the cochain form of the compatibility of the finite Tate–Nakayama
isomorphisms with inflation, used to pass from one finite Galois splitting
field of a torus to a larger one.

## Setting

Let $\pi:G\to H$ be a surjective homomorphism of finite groups with
$|G|=n|H|$, so that $n$ is the order of the kernel. The coefficients are
integral representations (`Rep IntegralScalar`):

- $A_H$ of $H$ and $A_G$ of $G$, with a linear map $\iota:A_H\to A_G$ such
  that $\iota(\pi(g)a)=g\,\iota(a)$;
- $D_H$ of $H$ and $D_G$ of $G$, with $D_G$ free of finite rank and a linear
  isomorphism $\tau:D_H\to D_G$ such that $\tau(\pi(g)x)=g\,\tau(x)$.

Let $a_H$ and $a_G$ be inhomogeneous 2-cocycles, where $a_G$ represents a
class satisfying `IsTateClass` (on every subgroup $S$ of $G$: vanishing of
$H^1(S,A_G)$, and the restriction of the class generates $H^2(S,A_G)$ and has
order $|S|$). Assume the inflation relation
$$
\iota\bigl(a_H(\pi g,\pi g')\bigr)=n\,a_G(g,g')
 +\bigl(g\,\beta(g')-\beta(gg')+\beta(g)\bigr)
$$
for some 1-cochain $\beta:G\to A_G$. For global fundamental classes this is the
inflation law $\operatorname{inf}(u_{E/F})=[L:E]\,u_{L/F}$ for finite Galois
extensions $F\subset E\subset L$.

## Conclusion

For $x\in D_H$ with $\sum_{h\in H}h\,x=0$ let $z_H$ be the norm-zero cocycle
$z_H(h)=\sum_{t\in H}a_H(h,t)\otimes ht\,x$, and $z_G$ the one of $a_G$ and
$\tau x$. Then there is $v\in A_G\otimes D_G$ with
$$
(\iota\otimes\tau)\bigl(z_H(\pi g)\bigr)-z_G(g)=g\,v-v\qquad(g\in G).
$$
So the inflation of the class of $z_H$ is the class of $z_G$; note that no
factor $n$ appears, although the fundamental classes differ by $n$.

## Provenance

The statement is derived. The finite Tate–Nakayama theorem in the form
`Langlands.Endoscopy.LocalDuality.FiniteTensorStatement` identifies the
classes of norm-zero cocycles with the torsion coinvariants of the lattice.
Inflation from $H$ to $G$ corresponds there to the identity of the lattice,
which is the classical fact that the limit of the Tate–Nakayama isomorphisms
$\hat H^{-1}(\operatorname{Gal}(E/F),X_*(T))\cong H^1(\operatorname{Gal}(E/F),C_E\otimes X_*(T))$
over splitting fields $E$ is formed with the coinvariant projection on the
left and inflation on the right. This file states the result and does not
prove it.
