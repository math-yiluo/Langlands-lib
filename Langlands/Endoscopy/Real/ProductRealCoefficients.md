# Exact coefficients of the compact real Weyl numerator

For connected real points, fix a compact Cartan, a positive system $Q$
and a genuine character $τ$ on the $ρ$-cover. Let $τ_w$ denote its
precomposition with the real Weyl map of $w$, as a continuous character
(`translatedCharacter`). For $c\in\mathbb C$ define `orbitCoefficients` by

$$
 A=\sum_{w\in W_{\mathbb R}}c\,\epsilon(w)\,[τ_w],
$$

where $\epsilon$ is `cartanWeylSignature` and brackets denote a basis
vector in the finitely supported functions on continuous characters.
This sum adds all contributions to coincident translates.

Suppose $Θ$ is continuous on the regular set and satisfies `StrongFormula`
with the base character of $τ$ and scalar $c$. By
`strongFormula_iff_expansion` and `quotient_iff_expansion`, the formula
extends to regular Cartan elements. At a regular point of the cover,
`weylQuotient_mul` computes the product with the Weyl denominator.
Recovering $τ$ from its base character and distributing over the finite
sum proves `StrongFormula.numerator`, the equality with
`rhoCoverCharacterSum` of $A$. Uniqueness of such sums on the regular
set (`eq_of_eqOn_rhoCoverCharacterSum`) identifies every coefficient
of $Θ$ on the cover with the corresponding entry of $A$.

A nonzero entry must come from a translate. If the real Weyl orbit is
free, all other summands vanish at $τ_w$, leaving $c\epsilon(w)$.
`StrongFormula.coefficient_iff_translate` characterizes any prescribed
nonzero coefficient by its unique translating element and this value.
For $c\ne0$, `StrongFormula.nonzero_iff_translate` identifies the support
with the entire real Weyl orbit. Freeness for a regular differential is
proved in `ProductRealRegularOrbit`. The character formula itself is a
hypothesis throughout the comparison.
