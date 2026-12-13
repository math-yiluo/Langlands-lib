# Unitary coefficient exponents from open-chamber expansions

`HilbertChamberFamily P π` chooses an expansion on the open positive chamber
of $P$ for every coefficient $g\mapsto\langle x,\pi(g)y\rangle$ of smooth
$K$-finite vectors. Each expansion has finite leading set. For an inner-type
group and a minimal pair, `nonempty_of_admissible` constructs a family for
an admissible unitary representation equipped with compatible Harish-Chandra
actions. Indeed, admissibility gives finiteness of $y$ under the enveloping
center, hence center finiteness of its coefficient. Unitarity on $K$ gives
bifiniteness. `coefficient_finiteness` collects these two inputs to
`ParabolicPair.exists_chamberCoefficientExpansion`.

This construction adapts `HilbertCoefficientPolynomials` and
`LanglandsClassification.StrictExponentSquareIntegrability` to the
sufficient direction of the square-integrability criterion. Their
`HilbertCoefficientFamily` includes an integrability equivalence for all
admissible powers. Here the polynomial comparison uses only chamber
expansions with finite leading sets and a uniform bound from unitarity.
The normalization for the application is that of
`StrictCoinvariantSquareIntegrabilityStatement`, following Wallach,
*Real Reductive Groups I* (1988), printed pp. 116, 138–139 and 154–155.

## Polynomial identities

For fixed $x$ and exponent $\nu$, `polynomialMap` sends $y$ to the
polynomial at $\nu$ and compact arguments $(1,1)$. Uniqueness of chamber
series applied to sums and scalar multiples proves complex linearity.
The same uniqueness transfers compact arguments $(k,l)$ to the vectors
$k^{-1}x$ and $ly$ when $K$ acts unitarily.

For $Y$ in the split part, differentiate the coefficient using the given
infinitesimal action. Comparing with the termwise derivative gives
`polynomialMap_split`, which sends $d\pi(Y)y$ to
$\partial_Y p+(\nu(Y)-\rho_P(Y))p$ for the polynomial $p$ of $y$.
For $Y$ in the root space of $-\beta$ with $\beta$ positive,
`inner_action_dπ_rootVector` expresses the resulting coefficient using
shifts by $\beta$ and $2\beta$. Comparing the series shows that the
polynomial of $d\pi(Y)y$ vanishes if all upward shifts of $\nu$ of
positive height vanish throughout the family (`polynomialMap_root`).

## Domination on the closed chamber

Unitarity bounds each coefficient by $\|x\|\,\|y\|$. Apply
`leadingExponents_sub_rho_le_of_closedChamber_bound` with growth exponent
zero. Every active exponent is a leading exponent minus a sum of positive
roots, so $\operatorname{Re}\nu(H)\leq\rho_P(H)$ on the closed chamber.
This bound is independent of the two vectors.

Starting from any active $\nu$, consider root sums $\gamma$ for which
$\nu+\gamma$ has nonzero polynomial at $(1,1)$ for some pair of vectors.
Compact transfer supplies the zero shift. At the regular element $H_0$,
$\gamma(H_0)\leq\rho_P(H_0)-\operatorname{Re}\nu(H_0)$. Each positive
root has strictly positive value there, so only finitely many shifts occur.
`exists_maximal_polynomial` maximizes this value. The resulting exponent
$\mu$ has no further upward shift of positive height and dominates $\nu$
in real part throughout the closed chamber.

Take $P=L^{\mathrm{opp}}$ for a minimal pair $L$ and assume the associated
Harish-Chandra module is irreducible and admissible. Choose the first
vector so that the polynomial map at $\mu$ is nonzero. Positive roots of
$L$ are negative for $P$, so the root identity kills the images of the
nilradical of $L$. Since $\rho_P=-\rho_L$, the split action on the
polynomials is $\partial_Y+(\mu+\rho_L)(Y)$. Thus
`GKModule.mem_splitCoinvariantExponents_of_polynomial` gives $\mu$ as a
normalized ordinary coinvariant exponent of $L$. This proves
`dominated_by_splitCoinvariantExponent`. In particular, at $-H$ for $H$
in the original closed chamber, the scalar in the split action is
$-(\mu+\rho_L)(H)$, the negative of the unnormalized quotient weight.
