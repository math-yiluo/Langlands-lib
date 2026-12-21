# Cartan quotients and the alternating numerator

The model for `Cartan.weylQuotient` is the sum in Kaletha–Mezo,
arXiv:2605.06922v1, Corollary 4.4.5, p. 21. Its input `ψ` on the base Cartan
plays the role of the character with differential $d\tau-\rho$. At each
inverse Weyl conjugate of $t$, `rootQuotient` divides its value by
$\prod_{\alpha\in P}(1-\xi_\alpha^{-1})$ evaluated there. The sum runs over
the real Weyl group of the Cartan in the norm-one group. The definition uses
one representative per class, chosen by `Quotient.out`.

`quotient_iff_expansion` is a conversion of formulas. It assumes the
connected real points condition, an elliptic Cartan and a positive system.
For an arbitrary function $\Theta$ and scalar $c$ it identifies the equality
$\Theta=c\,\mathrm{weylQuotient}$ on **all regular Cartan elements** with
`IsWeylAlternatingExpansion` on the rho cover, using the character
$(t,z)\mapsto z\psi(t)$ and the same $c$. In particular it does not imply
that a given discrete representation has either formula. The paper uses
strongly regular elements, a parameter-adapted positive system and a specific
sign. These specializations are separate from the conversion.

In `rootQuotient_eq` the lift coordinate cancels in the ratio of the cover
character and Weyl denominator. The denominator is nonzero on the regular
set. By `weylDenominator_rhoCoverWeylMap` and the imaginary nature of all
roots, it changes by the imaginary signature under a Weyl map. This sign is
its own inverse. Multiplying each quotient by the original denominator thus
produces the corresponding signed cover character (`rootQuotient_weyl`).
Summing gives `weylQuotient_mul`. The proof compares the chosen Weyl maps
with the translates for arbitrary normalizer representatives. In the reverse
direction it lifts each regular point by surjectivity of the cover and
cancels the denominator.
