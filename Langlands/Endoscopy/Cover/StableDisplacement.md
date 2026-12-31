# Stable displacement on a reference torus

Kaletha, *Covers of reductive groups and functoriality*, arXiv:2209.14357v2,
§4.2, pp. 61–62, uses $g^{-1}\sigma(g)$ in the law following (4.2.1).
This page gives the calculation in the simply connected torus used by
`TransferFactor.Invariant`, for a nonarchimedean local field and a separable
closure. It applies when the conjugators lift to the simply connected cover.

`ConjugatesToReference` means that $k_i$ takes $\delta_i$ to the image of
$t\in T(F)$. The centralizer of this image over the separable closure must
lie in the chosen torus. `IsStableDisplacement` specifies the quotient
$c=c_2/c_1$ of the two classes represented by $k_i\sigma(k_i)^{-1}$ in
$H^1(F,T_{\mathrm{sc}})$. The class predicate quantifies over conjugators.

`StableDisplacementStatement` asserts that $g=k_2^{-1}k_1$ takes $\delta_1$
to $\delta_2$, that $c$ exists uniquely, and that it has a locally constant
representative with image
$$
k_1(g^{-1}\sigma(g))k_1^{-1}.
$$
Thus either pair of conjugators gives the same class in reference coordinates.
For any $s$ whose restriction $\kappa$ to the simply connected torus is fixed,
the Tate–Nakayama value $v=\langle c,\kappa\rangle$ is unique. The inverse
class, the convention attributed to Kottwitz–Shelstad 1999 §5.3 by Kaletha
on p. 62, has value $v^{-1}$. This explains the inverse exponent when using
that convention for the prime factor.

Write $d_i$ for `deltaIIIOne` at $\delta_i,t,s$, and $d'_i$ for the value at
$s^{-1}$. The asserted equalities are
$$
d_2=v^{-1}d_1,\qquad d'_i=d_i^{-1},\qquad d'_2=v d'_1.
$$
This is the third-term calculation for the quasi-split sign convention.
The other terms of the transfer factor and transport between different
reference tori are separate questions.
