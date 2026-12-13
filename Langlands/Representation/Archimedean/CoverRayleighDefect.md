# Change of exponent and the compact pairing error

For a minimal parabolic pair on a finite central cover, write $H$ for the split
coordinate and $B$ for the compact Frobenius map of a Jacquet eigenquotient.
The formula `frobeniusSectionAt_apply` gives the factor relating the sections
with parameters $\eta$ and $\zeta$ and the same compact restriction. It is

$$m(g)=\exp((\eta-\zeta)(H(g))).$$

`exponentMultiplier` defines this factor. It equals one on the covered compact
group $K$ and is left $K$-invariant by uniqueness of the split coordinate.
The smooth coordinate on the base in `exists_coverSplitCoordinate_base`
gives smoothness upstairs. Thus the derivative of $m(\exp(-tX)k)$ at zero
is the differential of $g\mapsto m(g^{-1})$ at one evaluated on
$\operatorname{Ad}(p(k)^{-1})X$. This is a continuous scalar $b_X(k)$.

Take $\eta$ to be the normalized Jacquet exponent and $\zeta$ its Hermitian
dual. Write $L_X$ for the compact Lie operator at $\zeta$ and $D_X$ for the
original derived action. Compact restriction determines the section at
$\zeta$. Applying the product rule and `hasDerivAt_frobeniusSection` at
$\eta$ proves `exists_frobeniusLieDefect`, namely

$$ L_X Bu = B D_X u + b_X Bu. $$

Assume inner type. Let $A$ be the compact Frobenius adjoint, $T=AB$ and
$U_X=iD_X$. Then `frobeniusAdjoint_lie` gives
$T U_X-U_X T=-iA(L_X B-B D_X)$. For the Haar square class $Ju$ of $Bu$,
`inner_rayleighNormal` and symmetry of $U_X$ express the pairing error
$\langle JU_Xu,Jv\rangle-\langle Ju,JU_Xv\rangle$ by this commutator.
Using `inner_frobeniusAdjoint`, the absolute value is bounded by
$\|b_X\|_\infty\|Ju\|\|Jv\|$ by Cauchy–Schwarz. Taking real parts and
summing the bounds for a finite Lie algebra basis proves
`almostSymmetric_rayleighTest` in the underlying real Hilbert spaces.
