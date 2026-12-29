# Semisimple matrices in a pinned coset

`PinnedMatrixCosetStatement` is a matrix formulation of the change of
coordinates used to write $\tilde s=s\hat\theta$ with $s\in\hat T$ in
Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.1.5, p. 9. It separates two facts used for this step.

Let $G$ be an affine group scheme over an algebraically closed field of
characteristic zero, with closed matrix realization $R$. If $R(p)$ acts
semisimply for a rational point $p$ of $G$, then so does $S(p)$ for every
matrix representation $S$ indexed by a finite ordinal.

Now give $G$ a split pinning with torus $T$. Suppose a finite order matrix
$z$ acts by conjugation on $R(G)$ as an automorphism of the pinning.
Then any semisimple matrix $s$ with $sz^{-1}\in R(G)$ satisfies
$$
 R(x)sR(x)^{-1}=R(t)z
$$
for some rational points $x$ of $G$ and $t$ of $T$, using the pinned
inclusion of $T$ in $G$. Here semisimplicity always concerns the induced
linear endomorphism. This gives the torus coordinate by conjugating the
element while keeping the pinning fixed. It does not specify a pinning
of the connected centralizer.
