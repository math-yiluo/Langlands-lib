# Weighted unit comparison by a principal-unit shift

`kpWeightedUnitShift` derives a `RelativeUnitComparison` from the integral-slope
orbital identity. Let $E/F$ be an unramified Galois extension of $p$-adic fields of
degree $d=m+1$ and let $\kappa$ be a continuous circle character with norm kernel.
Write $J=\mathrm{GL}_d(\mathcal O_F)$ and $q$ for the residue cardinality of $F$.
Take $u,b\in J$, with $b$ regular semisimple, and suppose

$$
 u=\eta(1+\pi^k b),\qquad k\ge0,\quad |\eta-1|<1
$$

for a uniformizer $\pi$. Suppose $g$ and $b$ have the same integral conjugation support,
meaning $y^{-1}gy\in J$ exactly when $y^{-1}by\in J$. Assume also that $\kappa(\det y)=1$
on this support. For a character $\omega$ with complex values equal to those of
$\kappa\circ\det$, the comparison has weighted side at $u$ with coefficient $A$ and
unweighted side at $g$ with coefficient $B$, provided

$$
 A(-1)^{(d-1)k}q^{(d-1)dk/2}=B.
$$

As in `RelativeUnitComparison`, the equality is for a common centralizer of $g$ and $u$
on which $\omega$ is trivial, with any regular right-invariant quotient measure.

The proof sets $x=\pi^k b$. Integrality of the characteristic coefficients of $b$ and
the determinant unit condition give the slope criterion for $x$, and hence its determinant
order $kd$. The shift identifies the centralizers of $u$ and $x$. Apply
`cyclicIntegralSlopeOrbital` to $x$ with the determinant slice at $\det x$.
On each conjugate the determinant valuation is unchanged, and
`mem_J0_iff_inOrd_of_eq_smul` makes membership in the order equivalent to the corresponding
conjugate of $u$ lying in $J$. On the rotation side `cyclicFullShape_rotation` cancels
$\pi^k$, leaving the test of $J$ at the conjugate of $b$. There the support and character
hypotheses give exactly the unweighted test at $g$. Evaluating the descended orbit
functions on quotient representatives identifies both integrals with those of the
relative comparison.
