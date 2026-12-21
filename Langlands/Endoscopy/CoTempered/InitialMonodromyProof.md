# Replacing the denominator and evaluating the quotient

`initialMonodromy` proves `InitialMonodromyStatement`. First fix one GL weight and incorporate it in $z$. Put $R=\sqrt q$, $Y=R^y$, and $T=q^{-s}$. For the original lengths $1,2y+1$, the two numerator Euler factors are $1-zT$ and $1-zT/Y^2$. The denominator factors are $1-zT/R^2$ and $1-zT/(Y^2R^2)$. Passing to the two length-$y+1$ blocks at $z/Y$ and $zY$ just reverses the two lists. Their monomials multiply to $(-RTz)^{2y}$. The proof uses only $Y\ne0$ here, so the identity even holds at zeros of the Euler factors with Lean's total division.

Multiply over the spectrum and the GL weights, then induct on the set of replacements. The exact decomposition `initialRest_add` puts the retained blocks back, proving the pointwise denominator equality, including $y=0$.

For the untwisted denominator, `segmentZeta` gives nonvanishing and the quotient for each eigenvalue on a punctured neighborhood. Multiset induction and finite intersection combine these neighborhoods over the spectrum and GL weights. `rawZetaTerm_product` gives the reflected product `zetaBlock`. A last multiset induction combines the quotients over all original blocks and uses the denominator equality. No possibly singular quotient is specialized during this calculation.
