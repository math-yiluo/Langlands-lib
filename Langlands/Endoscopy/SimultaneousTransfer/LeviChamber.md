# Rational descent for a geometric Levi chamber

Let $F$ be a nonarchimedean local field of characteristic zero and
$K=\bar F$. Take a rational twisted Levi in the sense of
[`LeviCoordinates`](LeviCoordinates.md), with the affine and finite type
conditions of `LeviChamberStatement`. Write $i:M\to G$ for the group
inclusion and $j(m)=i(m)z$ for the inclusion of twisted spaces. Write
$p^x=x^{-1}p\alpha(x)$ for the right action in the ambient group and
$m^t=t^{-1}m\beta(t)$ for the one in the Levi.

A `GeometricChamber` is a subset $C$ of $M(K)$ stable under Galois and
under twisted Levi conjugation, with the following separation property.
For $m,n\in C$, every $x\in G(K)$ such that $j(m)^x=j(n)$ belongs to
$i(M(K))$. This definition only specifies the properties of a chamber
needed for descent. In particular it does not demand regularity.

Put $D=C\cap M(F)$ using extension of scalars, as in `rationalPart`.
The statement has two conclusions.

* For $p\in G(F)$ the rational twisted conjugacy class of $p$ meets
  $j(D)$ if and only if its geometric twisted conjugacy class meets
  $j(C)$. The latter property is `enters` applied to the extension of $p$.
* For $m,n\in D$ and $x\in G(F)$ with $j(m)^x=j(n)$ there exists
  $t\in M(F)$ with $i(t)=x$ and $m^t=n$. Taking $m=n$ gives containment
  of the full rational centralizer in the rational Levi.

The origin of the criterion is the flag lifting argument in
[Levi class descent](LeviClassDescent.md). Indeed, if $j(m)^x=p$ with
$m\in C$ and $p$ rational, then $x\sigma(x)^{-1}$ carries $j(m)$ to
$j(\sigma m)$ for every Galois element $\sigma$. Separation makes the
left Levi coset of $x$ invariant. One can lift the associated rational
flag and apply the retraction of the parabolic onto its Levi, obtaining
$x=i(t)g$ for $t\in M(K)$ and $g\in G(F)$. Then $j(m^t)=p^{g^{-1}}$
is rational. Injectivity and Galois equivariance of $j$ imply that $m^t$
is rational as well.

This is an internal geometric reduction for the translated Levi classes
in the principal Jacquet comparison of Xu, *On the cuspidal support of
discrete series for p-adic quasisplit Sp(N) and SO(N)*, Appendix C.
Its use for a particular chart requires checking the geometric separation
property, for example by distinguishing the blocks of a flag.
