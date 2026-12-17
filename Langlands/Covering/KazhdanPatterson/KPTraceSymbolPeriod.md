# A period for the Hilbert-symbol twists

For a trace place of rank $R=r+1$, fix $u\in F^\times$. Compose the character $H(u,-)$ with the faithful coefficient character and evaluate on the projected determinant. This character factors through the power classes, giving `symbolClass`. Let $T(j)$ be the distribution of the twist of a genuine term by the $j$th power of this character, evaluated on a fixed Schwartz–Bruhat function on the cover.

`KPTracePlace.symbolPeriod` proves `SymbolPeriodStatement`. With $e=R(2c+1)-1$ and $d=\gcd(n,e)$, one has $T(j+d)=T(j)$ and

$$
\frac{1}{n}\sum_{j=0}^{n-1}T(j)=\frac{1}{d}\sum_{j=0}^{d-1}T(j).
$$

The statement gives a period, which need not be minimal. There is no residue characteristic restriction.

## Proof

Choose Bézout coefficients $a,b$ with $na+eb=d$. By `commutator_scalar_lift`, the commutator of a lift of the scalar $u^b$ with $x$ is the coefficient $H(u,\det(\operatorname{pr}x))^{be}$. The coefficient group has exponent dividing $n$, so this is the $d$th power of the symbol. Each twist remains genuine. `Clifford.equivTwistOfConj` therefore gives an equivalence from the $j$th twist to the $(j+d)$th twist. Equivalent representations have equal character distributions. The equality of averages follows by splitting the sum into $n/d$ consecutive periods.
