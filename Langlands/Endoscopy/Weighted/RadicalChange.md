# Conjugation on a unipotent radical

Let $F$ be a nonarchimedean local field of characteristic zero. Let $G$ be
smooth and affine over $F$ and let $\chi$ be an $F$-cocharacter. Write $M$
for its centralizer and $N$ for the subgroup contracted to one by $\chi$.
`radicalSpace` is the image of $\operatorname{Lie}(N)$ in $\operatorname{Lie}(G)$,
using the differential of the inclusion. We use the topology on rational
points and the induced Borel sets on $N(F)$.

For $z\in M(F)$ consider the change of variables determined by
$$
n^{-1}zn=z\,c_z(n),\qquad c_z(n)=z^{-1}n^{-1}zn.
$$
This is `radicalChange`. Its definition uses conjugation by $z^{-1}$ followed
by inversion and multiplication on the right by $n$. The order of the factors
fixes which adjoint action occurs in the determinant.

`RadicalChangeStatement` says that if $A$ acts on `radicalSpace` by
$1-\operatorname{Ad}(z^{-1})$ and $\det A\ne 0$, then $c_z$ is bijective and
$$
(c_z)_*du=|\det A|_F^{-1}du
$$
for any single Haar measure $du$ on $N(F)$. Here $|\cdot|_F$ is the residue-normalized
absolute value. The affine instance for the dynamic unipotent scheme is explicit.

The source of the formula is Arthur, *The local behaviour of weighted orbital
integrals*, (5.3) on p. 247 and the substitution following (6.2) on p. 251.
In the connected centralizer, take $z=a\xi$ with $a$ in the split center of
the Levi and $\xi$ in its unipotent class. Then $n^{-1}a\xi n=a\xi c_z(n)$,
so this change keeps $\xi$ fixed. The formulation isolates the group Jacobian
in that substitution, allowing any such $z$ with invertible differential.
It does not evaluate the remaining weighted integral or identify its limit in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue* I, II.1.5.
