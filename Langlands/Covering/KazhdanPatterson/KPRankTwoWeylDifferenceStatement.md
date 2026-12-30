# Finite differences at an outside place with distinct roots

`KPRankTwoWeylDifferenceStatement` is an internal criterion for the discrete moments in a comparison of rank-two truncated traces. It concerns one outside place $w$ in a set $W$. Write $\chi(z)=\operatorname{tr}(z)^2/\det(z)-4$ for a pair of nonzero complex numbers. The normalization by the determinant makes this independent of a common scalar.

## Hypotheses on one expansion

`KPWeylLineExpansion w F` takes a family indexed by a real radius $R$ and a mixed word $l$. There are unitary lines $v_i(t)$ at all places, four complex functions $a,b,c,d$ of $(i,t)$ and a real step $s$. Put $E_R(t)=\exp(2iRt)$ and form the diagonal
$$
 P_R=R a+b+E_R c-E_{-R} d.
$$
For every sufficiently large $R$, each $P_R(i,\cdot)$ is integrable and the integrals of the norms are summable in $i$. For each word, the sum of the integrals of $\operatorname{word}(l,v_i(t))P_R(i,t)$ differs from $F(R,l)$ by a quantity tending to zero at positive infinity. Wherever either $c$ or $d$ is nonzero, require
$$
 \chi(v_i(t)(w))=(E_s(t)-E_{-s}(t))^2.
$$
This holds, for example, for entries obtained from the same scalar by multiplying by the opposite phases $E_s$ and $E_{-s}$.

The model comes from `DiagonalExpansion` in `KPRankTwoDiagonalAsymptotic`. The factor of two in the slope and the denominators of the two crossed terms can be absorbed in the coefficients. The support condition is motivated by determinant types as in `KPRankTwoBorelWeylSupport`. It is an explicit hypothesis. The point of using the square of $\chi$ is that second differences in $R$ remove the affine part, and another shift separates the two phases after multiplication by bounded factors. This suggests a way to work with absolute integrability of the whole diagonal without a separate estimate for each numerator near zero.

## Conclusions

Prefixing $l$ by $(w,4,-2)$ and subtracting eight times the prefix $(w,2,-1)$ and adding sixteen times the original word inserts $\chi^2$. The resulting combination of the values of $F$ satisfies `LineAsymptotic` with height $R$. Each word has its own linear term, and the constants are given by one `LineTrace`.

Let $G$ have another such expansion at $w$, with independent data. Suppose for a complex scalar $n$ that $F-nG$ has a wordwise affine asymptotic with constant $B-T$, where $B$ is a `LineTrace` and $T$ is a `KPDiscreteWordSum` with pairs $z$ and weights $e$. Let $y$ be a Hermitian system with distinct entries at $w$. For any injection $i$ whose image on the support of $e$ consists precisely of the systems agreeing with $y$ in trace and determinant everywhere, the conclusion is `KPDiscreteHeckeMoment W (e ∘ i)`. This is the fibre separation problem of `KPSignedPacketMomentStatement` with a multiplier nonzero on the selected fibre. The criterion leaves the construction of the expansions and the case of a repeated root at every outside place open.
