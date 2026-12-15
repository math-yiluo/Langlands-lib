# Corrected norms of Kummer generators

Suppose a field $F$ contains a primitive $n$th root of unity, with $n>0$. Let $E/F$ be a finite Galois splitting field of $X^n-x$ with $x\in F^\times$, and let $t$ be any root in $E$. Write $e=[E:F]$.

`EllipticStar.generator_binomial` gives $e\mid n$, $t^e=a\in F$ and $F(t)=E$. In fact the Kummer character embeds the Galois group into the $n$th roots of unity. Its values have $e$th power one, so $t^e$ is fixed. Any automorphism fixing $t$ has trivial character and hence is the identity.

`EllipticStar.kummerGeneratorNorm` proves `KummerGeneratorNorm` for these fields. If $e=2m$, then $(-1)^m N_{E/F}(t)$ is a nonsquare. Indeed, the minimal polynomial is $X^e-a$ by generation and degree, so $a$ is a nonsquare and $N(t)=-a$. For a primitive $e$th root $ζ$ in $F$, we have $ζ^m=-1$, so $(-1)^{m+1}=ζ^{m(m+1)}$ is a square. This proves the claimed square class.

The correction arises in the projection of a quadratic symbol from the radical field when a norm is a square and the sign also contains the symbol of $-1$ against its square root.
