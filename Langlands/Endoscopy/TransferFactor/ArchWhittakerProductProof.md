# Whittaker normalization of the product at infinity

`Arch.Whittaker.normalizedProduct` proves
[`NormalizedProductStatement`](ArchNormalizationStatements.md) for
ordinary endoscopy at a real or complex place. It uses the conventions of
Kottwitz and Shelstad, *On splitting invariants and sign conventions in
endoscopic transfer* (2012), §5.5, (5.5.1)–(5.5.2).

Fix quasi-split transfer data, an absolute value and common additive data
$\psi$. Let the two functions satisfy `IsWhittakerNormalizedD` and
`IsWhittakerNormalizedPrime`. At $(h,g)$ assume strong regularity of $g$
and admissibility of $c$ and `c.invChi` for $D$ and $c'$ for $D'$.
Write $V=V_G-V_H$ for the virtual representation on the character lattices
of the splitting tori, complexified. Both normalizations multiply by the
same scalar $\epsilon_L(V,\psi)$. Hence
$$
\begin{aligned}
\Delta_D^\lambda(h,g)\Delta'_\lambda(h,g)
 &= \epsilon_L(V,\psi)^2\,\Delta_{D,0}(D,c)\Delta_0(D',c') \\
 &= \det V(\operatorname{rec}(-1))\,\Delta_{IV}(c)^2.
\end{aligned}
$$

The proof takes the real or complex field isomorphism from `AdditiveData`
and the inverse datum relation from the prime normalization. With these
inputs, [the unnormalized product](ArchDPrimeProductProof.md) supplies
the square of the discriminant term. The first conclusion of
[`epsilonSign`](ArchWhittakerSignProof.md) identifies the square of the
common scalar with the determinant, giving the sign in the second line.
