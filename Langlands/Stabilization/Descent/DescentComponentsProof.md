# Proof of the fixed component quotient formula

`descentComponents` supplies the quotient step of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VII.8.4(5)–(6),
p. 921. Identify the geometric centralizer $Z$ with its image under `C.i`
and write $I$ for the image of the descent subgroup. The hypotheses give
an equivariant surjection $\pi:Z\to Q$ with kernel $I$ and $Q$ finite.
Set $H=\pi(Z^\Gamma)\le Q^\Gamma$. The desired bijection sends the left
coset $\pi(z)H$ to the double class $IzG^\Gamma$.

Apply $\pi$ to $z\sigma(z)^{-1}$. By the kernel and equivariance properties,
the boundary belongs to $I$ exactly when $\sigma$ fixes $\pi(z)$. For two
such elements $x,y$, equality of cosets of the rational image means
$\pi(r)=\pi(x)^{-1}\pi(y)$ for some fixed $r\in Z$. Then
$y(xr)^{-1}\in I$, giving equality of double classes. Conversely, in an
equality $y=txg$ with $t\in I$ and $g$ fixed in the ambient group, lift
$t$ to the kernel inside $Z$. The element $(tx)^{-1}y$ maps to $g$ and is
fixed by equivariance and injectivity. Its component gives the required
rational multiplier.

Choose a component representing each coset, then a geometric lift. The
equivalence just proved shows that the resulting map to double classes
has the required value on every lift and is injective. The final fixed
right factor in the definition of `fibre` can be dropped, proving
surjectivity. In particular `fibre` is finite. The kernel of the restriction
of $\pi$ to $Z^\Gamma$ is $Z^\Gamma\cap I$. The first isomorphism theorem
and the count of left cosets give

$$
|H|=[Z^\Gamma:Z^\Gamma\cap I],\qquad
|\mathrm{fibre}|\,[Z^\Gamma:Z^\Gamma\cap I]=|Q^\Gamma|.
$$

The quotient by the kernel is a group. For $Q^\Gamma/H$ the proof uses
only the set of cosets, so $H$ need not be normal.
