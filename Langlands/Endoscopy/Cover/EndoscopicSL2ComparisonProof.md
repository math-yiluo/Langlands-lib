# Comparing the elliptic SL₂ factors

`Langlands.Endoscopy.Cover.EndoscopicSL2.comparison` proves the
[matrix comparison](EndoscopicSL2Comparison.md) corresponding to Kaletha,
*Covers of reductive groups and functoriality*, (4.2.1), (4.3.1)–(4.3.4),
Proposition 4.5.1, Remark 4.5.2 and the calculation through (4.5.1)
(pp. 61–63, 65–67). The proof imports the theorem
`Langlands.Endoscopy.Cover.EndoscopicSL2.weil` of the module
`Langlands.Endoscopy.Cover.EndoscopicSL2WeilProof`, which proves
`WeilStatement`, and uses its last clause, the formula for `thirdTwo`.

## Signs and characters

Under `LocalClasses d`, `exists_nonNorm` gives a nonnorm. For `exists_chi`
restrict the lift sign to the scalar kernel and extend the resulting
character along the injective map $F^\times\to E^\times$ using
`exists_complex_character_extension`. The kernel formula identifies
its restriction with $\kappa$. This gives a character of $E^\times$
satisfying `IsChi`; no continuity is asserted.

Both the norm weight and the relative class sign are fixed by inversion,
including their zero cases. Thus `withLift_eq` reduces the internal lift
calculation to `pinnedRoot_two_lifts`. Genuineness and the factor
$\kappa(b)$ for rescaling the pinning follow from `pinnedRoot_genuine`
and `pinnedRoot_change`.

For $p=(y,x)$ in the pullback, `mu_iff` characterizes
$\mu(p)=e(x)\eta(y)^{-1}$ by its values on the kernel and the section.
Here $e$ is the lift sign. Restricting $\mu$ along `auxiliaryCenter` gives
$\eta(b)^{-1}$ for a scalar $b$. If $q$ lies over the same point as $x$,
apply `auxiliaryMu_rootChi` to $(y,q)$ and substitute the
[relative Weil calculation](EndoscopicSL2WeilProof.md) of `thirdTwo`.
This identifies the numerator of the character quotient with $\mu(y,q)$.
Dividing by $\mu(y,x)$ cancels the twist and leaves $e(q)e(x)$ since
$e(x)^2=1$. This is `quotient_eq`.

## Descent and normalization

On matching pairs `classicalValue_eq` substitutes
$\chi(y/\bar y)^{-1}\eta(y)^{-1}$ for `thirdTwo` and removes the inverses
of the two signs. Off the matching locus the value vanishes. This gives
the underlying function of `pinnedAuxiliary` at `inverseRestriction χ`,
so its scalar transformation follows from membership in the auxiliary
space. The lemma `pinnedAuxiliary_comparison` now gives
$D(y)=\mathrm{pinnedRoot}(t,x,\delta)\mu(p)$.

Multiplication by $L^{-1}$ gives the Whittaker identity on the cover.
For $L^2=\kappa(-1)$, separate the twist and apply
`whittakerClassical_mul_rootFactor` to restore the discriminant. This
gives $\kappa(t)\,\mathrm{factor}(v,L,y/\bar y,\delta)\eta(y)^{-1}$.
