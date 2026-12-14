# Joint eigenvalues detected by diagonal packet moments

For scalar tuples $a,b$ on a finite set, `packetEigenvalueFactor a b i` is $|b_i-a_i|^2$ viewed in $\mathbb C$. This is the diagonal factor for applying $T_i-a_i$ to an eigenvector of $T_i$ with eigenvalue $b_i$.

`HasScalarPacketMoments.atom_of_eigenvector` treats the word vectors formed from a packet by these differences. Suppose the $T_i$ commute with one another and with their adjoints on the given complex inner product space. Assume the scalar moment formula for every word with the above factors for a varying tuple $b(z)$ and one additional tuple $d$ with coefficient $c$. If $\sum_i|b_i(z)-a_i|^2$ is essentially bounded and $b(z)\ne a$ almost everywhere, a nonzero pairing of the packet with a joint eigenvector of tuple $a$ implies $c\ne 0$ and $d=a$.

## Derivation

The adjoint of $D_i=T_i-a_i$ is $T_i^*-\overline{a_i}$. Subtracting these scalar operators preserves the required commutations. `eigenvalues_of_inner_ne_zero` proves the result for the joint kernel of the differences. Choose $M$ to be the larger of the essential upper bound supplied in the hypothesis and $\sum_i|d_i-a_i|^2$, and put $t=1/(1+M)$. Then $t^2 M<1$. `rescale` multiplies each word vector by $t$ to the power of its length and each diagonal factor by $t^2$.

Apply `HasScalarPacketMoments.atom_of_inner_ne_zero` from `Langlands.Analysis.ScalarPacketMoments` with $A=1-\sum_i(tD_i^*)(tD_i)$. Its scalar factor at $b(z)$ lies strictly between zero and one almost everywhere. At $d$ the same strict inequalities hold if $d\ne a$. The moment theorem forces the modulus at $d$ to be at least one and the coefficient to be nonzero, proving the claim. This argument allows the varying tuple to approach $a$ without a uniform separation bound.
