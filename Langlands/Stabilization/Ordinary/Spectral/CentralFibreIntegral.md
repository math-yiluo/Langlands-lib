# Compact central averages at a fixed height

This calculation relates the compact central projection `centralCompactAverage`
of `Geometric.LocalOrbitalSpace` to the local height quotient in Arthur,
*A stable trace formula III*, §4, proof of Lemma 4.3, printed pp. 56–57
(the unnumbered local estimate following the fibre integral). It is a
derivation for compact test functions. In particular it specifies the
factor relating a chosen central Haar measure to counting on heights.

Write $H(g)=b_0+L(g)$ for the height, $Z$ for a closed central subgroup
on which $L$ has compact fibres, and $\omega$ for its smooth unitary
character. Set $f_b=1_{H=b}f$ for a Schwartz–Bruhat test $f$, and write
$$
 A f(g)=\int_Z\omega(z)f(zg)\,dz,\qquad
 K=\{z\in Z:L(z)=0\}.
$$
Suppose $q$ has the cosets of $L(Z)$ as fibres. For an algebraic
distribution $U$ with $U(\ell_z f)=\omega(z)U(f)$, where
$\ell_z f(g)=f(z^{-1}g)$, `distribution_centralAverage` gives
$$
 U((A f)_x)=\operatorname{vol}_{dz}(K)
     \sum_{b\, :\, q(b)=q(x)} U(f_b).
$$
The sum uses each height once. The formula does not impose volume one.

For a single $b$, `shiftFibre` is the compact set $C=\{z:x+L(z)=b\}$.
`shiftWeight` is the character on $C$ extended by zero. `shiftKernel`
forms the product test $f_b(zg)1_C(z)\omega(z)$ by a change of variables
on $G\times Z$. Its partial integral in $z$ is $(A f_b)_x$ by the
height identity. The finite tensor decomposition underlying
`Distribution.distribution_partialIntegral` permits applying $U$ under
the integral without any topology on the dual. At fixed $z$ the
translate is $\ell_{z^{-1}} f_b$, so the character cancels and the
resulting integral is $\operatorname{vol}_{dz}(C) U(f_b)$.

For $q(b)=q(x)$, left translation by any point of $C$ carries $K$
onto $C$, giving equality of their volumes by `shiftFibre_mass`.
Otherwise $C$ is empty. Finally, the support of $f$ has finite height
image by compactness and local constancy. Expanding $f$ over this
finite set and summing the single-height identity proves the formula.
