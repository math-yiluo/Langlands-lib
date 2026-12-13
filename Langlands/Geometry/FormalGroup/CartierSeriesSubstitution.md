# Substitution in the truncated series ring

For the fractional powers used in Fontaine, *Groupes p-divisibles sur les corps locaux*, Chapter II, §6, pp. 111–113 and Chapter III, §5.2, pp. 155–157, it is useful to distinguish substitutions in the variable from operations on the coefficients. The following constructions are elementary consequences of the Hahn series model of `CartierSeries.C`.

The monomial $rX^q$ is the class of a single Hahn term for an allowed $q$. Multiplication adds the exponents and multiplies the coefficients, including the case in which the sum of exponents reaches the cut. The constant term embedding gives an $R$-algebra structure. For prime $p$, its injectivity follows by extracting the coefficient at zero, so the series algebra inherits characteristic $p$ when $R$ has characteristic $p$.

For prime $p$, `dilate p R` substitutes $X^p$ for $X$, giving the coefficient of $x$ at $q/p$ in degree $q<p$. The proof reindexes the convolution by division by $p$. If one index is at least $p$ and their sum is below $p$, the other index is negative and gives zero.

A `Weight p R` gives $w(0)=1$ and $w(a+b)=w(a)w(b)$ for allowed exponents $a,b$. The $R$-algebra endomorphism `scale w` multiplies each coefficient at $q$ by $w(q)$. The multiplicativity proof distributes across the finite convolution and needs the weight law only where both original coefficients are nonzero.

Given a system $r_{i+1}^p=r_i$, `Weight.ofRoots` gives weight $r_n^m$ to $q=m/p^n$. If $q=a/p^i$ also, the two expressions agree after raising $r_{i+n}$ to the equal powers $p^n a=p^i m$. The same common denominator proves the weight law. No invertibility of the $r_i$ is needed.
