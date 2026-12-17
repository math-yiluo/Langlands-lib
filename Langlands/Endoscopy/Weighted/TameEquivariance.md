# Tame sections and equivariance of reduction

Write $P$ for a `TameGrading` and $[z]$ for its lift of a residue
coefficient. For a tame depth $r=n/e$ in lowest terms, the section is
$s_r(z)=\pi_e^n[z]$. If $\sigma$ realizes $(\gamma,\zeta)$, the
statement `TameEquivarianceStatement` asks for the equality
$$
\sigma s_r(z)=s_r(\zeta_e^n\gamma(z))
$$
in the tame field, for every coefficient, including zero. This is
the refinement to multiplicative representatives of the equivariance
in Waldspurger, *Endoscopie et changement de caractéristique.
Intégrales orbitales pondérées*, §6.2, p. 1796. The choice of
representatives uses the prime-to-$p$ torsion lifts of nonzero
coefficients and the action on roots of the uniformizer from
*Endoscopie et changement de caractéristique*, §1.3, preprint p. 7.

The module proves valuation invariance by comparing the spectral
valuation along the field inclusion and the automorphism, then using
injectivity of the rational-to-real inclusion. Thus $\sigma$ acts on
every filtration piece by `onPiece` and preserves the kernel of its
reduction, characterized by strict valuation inequality.

`reduce_onPiece` deduces equivariance of the reductions **assuming the
section identity**. At a tame depth subtract the section of the
coefficient. The difference remains in the kernel after applying the
automorphism, so it suffices to reduce the transformed section.
When $p$ divides the reduced denominator, the valuation never equals
that depth. The entire piece therefore reduces to zero.
