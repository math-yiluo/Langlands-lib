# Return scalars along a wall

`returnRatio` proves `ReturnRatioStatement`. Write $B_P(s)$ for the opposite standard operator composed with the forward one at the same unitary parameter. The hypothesis gives $B_P(s)T=b_P(s)T$ for a fixed nonzero endomorphism $T$.

At the base, each arrow is a standard family from the base chart to itself. In its convergence region the integral is independent of the parameter by `same_chart` in `RootDenominatorProof`. Clearing its Laurent denominator makes the equality with a constant an identity between finite expansions. `FiniteExpansion.eq_of_eventually` extends that identity to all complex twists. Thus both arrows are constant on the regular set, and cancelling $T$ shows constancy of the base scalar.

For any chamber, choose a complex linear functional $l$ on endomorphisms with $l(T)=1$. Composing the two Laurent numerators and applying $X\mapsto l(XT)$ gives a Laurent numerator for $b_P$, with denominator the product of the two given denominators. Both scalar Laurent sums are nonzero on the regular set by regularity of the arrows and the hypothesis on $b_P$. Cross multiplication gives a Laurent quotient for $b_Q/b_P$ there.

For adjacent chambers apply `chamberWallReduction` with `standardIntertwining`, `standardComposition` and `standardReturn`. For each regular $s$, it gives a fixed $Z$ such that $B_Q(t)=B_P(t)Z$ at all sufficiently small wall translates $t$ of $s$. Invertibility of $B_P(t)$ gives

$$ ZT=\frac{b_Q(t)}{b_P(t)}T. $$

Comparison with the zero translate shows that the ratio is locally constant along the wall. Evaluating the Laurent sums at these translates gives the orbit identity in `Wall.polynomial_ratio`. That lemma yields ordinary polynomials in the phase of the specified lattice generator, both nonvanishing on the phase image of the regular set. Multiplication by $b_P$ gives the stated identity.
