# Sign of the mate with terminal coefficients

`terminalMate` specializes the direct mate to normalized induction in
Levi coordinates and the terminal quotient $D$ in a specified Levi degree.
Given $e:D r_Q i_Q A\simeq r_P X$, it transposes the composite of $e^{-1}$
with $D$ applied to the counit for $Q$. Its target is $i_P D A$. This is an
internal step in the component calculation for the induction comparison of
AGIKMS, Appendix B, §§B.2–B.5.

For compatible automorphisms of the two parabolics, let $S$ transport $A$
to $A'$ and $T$ transport $X$ to $X'$. Assume the square for $e,e'$ with
transports $D r_Q i_Q S$ and $r_P T$ commutes up to $z$ with $z^2=1$.
`terminalMate_component` proves that applying $i_P D S$ after the mate
equals applying $T$ before the other mate, multiplied by $z$.

`Transport.inv_square` first inverts a scalar when passing to inverse
isomorphisms, so the sign is unchanged. `Transport.onTerminal_square`
uses naturality of the signed terminal twist. Applying it to the counit
square allows the inverse comparison to be composed with the dual of the
counit. The adjunction calculation in `LeviCompatibility.transpose` then
gives the formula. The proof does not require the mate itself to be
invertible. `directInductionIso` gives sufficient categorical hypotheses
for invertibility of such a mate.
