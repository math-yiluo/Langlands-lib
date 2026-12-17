# Integral twists and Frobenius on the group of components

`Langlands.Endoscopy.Weighted.IntegralTwistClassesStatement` isolates the
integral group calculation behind the numerator of the multiplicity in
Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4 p. 153
(`waldspurger-2009-twisted-weighted-fl`). The calculation is based on
the manuscript *L'endoscopie tordue n'est pas si tordue, intégrales
orbitales* (`waldspurger-endoscopie-tordue-2006-manuscript`), §4.2
pp. 46–47 and §5.7 (ii)–(iii) pp. 65–68. The numbering in the manuscript
differs from the reference to [9] §5.6 on p. 153.

Let $\phi$ be an automorphism of a group $K$, let $I\le K$ with
$\phi(I)\subseteq I$, and let $q:I\to C$ intertwine $\phi$ with an
automorphism $\sigma$ of a finite abelian group $C$. Write
$d(y)=\phi(y)^{-1}y$. The remaining assumptions of `IntegralComponentData`
are

* every element of $C$ has a lift in $I\cap Z(K)$ of the form $d(y)$
  with $y\in K$,
* if $a\in\ker q$ is $d(y)$ for some $y\in K$, it is $d(b)$ for some
  $b\in\ker q$.

`IntegralTwist φ I` consists of the $y\in K$ with $d(y)\in I$.
`SameIntegralTwist` is equivalence under multiplication by $K^\phi$
on the left and $I$ on the right. The statement says that the value

$$
  \operatorname{integralTwistClass}(y)=[q(d(y))]\in
  C_\sigma=C/\{c\,\sigma(c)^{-1}:c\in C\}
$$

detects this equivalence exactly. For any exhaustive and separated
family of representatives indexed by $Y$ it gives a bijection
$Y\to C_\sigma$. Moreover $Y$ is finite and for every integral twist $y$,

$$
  |Y|=[I_y:I_y\cap\ker q],\qquad
  I_y=\{a\in I:y a y^{-1}\in K^\phi\}.
$$

Here $I_y$ is `twistFixedSubgroup φ I y`. In particular, the count
compares coinvariants with a subgroup of rational points at **each**
twist.

The two solvability assumptions are motivated by reducing a defect
$d(y)$ to a central lift $z=d(w)$ of the same component. Indeed,
$z^{-1}d(y)=d(w^{-1}y)$ lies in the kernel, so one may write it as
$d(b)$ with $b\in\ker q$. Then $d(yb^{-1})=z$. For a fixed component
of $C$, the defect of its central lift lies in the kernel, so the same
kernel hypothesis gives a fixed lift. This explains the role of the
invariants $C^\sigma$, which have the same order as $C_\sigma$.

For the application one takes $K$ to be the hyperspecial group over
the integers of the maximal unramified extension and $I$ its
intersection with $I_\eta=Z_M^\theta M_\eta$. The intended kernel is
the intersection with $M_\eta$. Verifying the assumptions there and
comparing the integral double classes and indices with the rational
ones in §5.4 are separate steps. The kernel condition only concerns
defects that already have a solution in $K$. This allows the use of
unramified cocycles in §4.2(ii) without assuming unrestricted
surjectivity of $d$ over the uncompleted ring.
