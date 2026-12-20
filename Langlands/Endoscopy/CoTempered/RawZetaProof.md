# Proof of the segment identities

`rawZeta` proves `RawZetaStatement`, the elementary identities from the left side calculation in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §7.3, pp. 126–127.

For each complex constant $c$, `euler_eventually_ne` shows that $1-c\exp(-s\log q)$ is nonzero on a punctured neighborhood of zero. For $c\ne1$ this follows by continuity at zero, and for $c=1$ by the nonzero derivative of the exponential there. `rawZetaTerm_ne` applies it to both Euler factors and uses $z\ne0$ for the monomial.

`rawZetaTerm_replace` sets $R=\sqrt q$, $A=R^a$, $Y=R^y$, so that the two shifted centers give $AY$ and $A/Y$, both with $B=Y$. Multiplying the two monomials to the power $y$ yields the unshifted monomial to the power $2y$. On the shifted side the Euler factors of the numerators are $1-zT/A$ and $1-zTY^2/A$, and those of the denominators are $1-zT/(AY^2)$ and $1-zT/A$. The unshifted side, of lengths $1$ and $2y+1$, has the same numerators and the same two denominators in the other order. The proof only cancels nonzero powers of $R$, so the equality holds for every $y$, $y=0$ included, and also at zeros of Euler factors, where both sides vanish (by Lean's convention $x/0=0$ when a denominator vanishes).

`rawZetaTerm_product` uses induction on the spectral multiset to reduce to one class. In the product of denominators it replaces $i$ by $n-1-i$, which negates the doubled weight and inverts its power of $R$. This gives exactly the denominators in `zetaTerm`. The numerators are unchanged.
