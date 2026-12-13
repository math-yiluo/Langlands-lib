# The rank-two Weyl numerator in the lift sum

For two multiplicative characters of $F^\times$, `rankTwoWeylNumerator` is the
sum over the two permutations of the diagonal entries,

$$N(d)=\alpha(d_0)\beta(d_1)+\beta(d_0)\alpha(d_1).$$

This is an auxiliary algebraic expression for evaluating the rank-two,
zero-twist right side of `IsKPCharacterLift`. The computation assumes the
specified formula for the weight. It does not identify any representation's
character.

## Summing over the roots

Suppose $n$ is positive and $F$ contains a primitive $n$-th root of unity.
`rankTwoWeylNumerator_average` computes the **sum** of $N(zd)$ over $z$ in
$\mu_n(F)^2$. Reindexing by a pair factors each Weyl term into two one-variable
sums. If a character is nontrivial on $\mu_n(F)$, translation by an element
where it is nontrivial forces its sum to vanish. Otherwise its sum is $n$
times its value at the original entry. Thus the result is $n^2N(d)$ when both
restrictions are trivial and zero in the other cases.

## Character normalization

In the nonarchimedean local field setting, suppose $n$ is nonzero in the
field. For $r=2$ and $c=0$ the centre degree is one, so the lift constant is
$|n|_F$. By `kpLocalUnitPowerIndex`, the factor $n^2/|n|_F$ equals
$[F^\times:(F^\times)^n]$. This proves `rankTwo_lift_index`.

For $x=g^{-1}\operatorname{diag}(d)g$ with $d_0^n\ne d_1^n$,
`rankTwo_lift_sum_split` assumes the weight at each
$g^{-1}\operatorname{diag}(b)g$ with $b^n=d^n$ is $N(b)$. It reindexes by
conjugation and `kpSplit_finsum_power_fiber`. The conjugation and diagonal
formulas for `kpTwistedStarMap` give the same star lift for every root, under
the specified Hilbert pairing and diagonal cocycle hypotheses. Applying the
preceding two computations therefore gives the power index times $N(d)$ or
zero, according to the two restrictions.

If $x^n$ is outside all conjugates of the split torus, every root is also
outside them, since split matrices have split powers. Thus any weight supported
on the split classes gives zero even with arbitrary additional factors, as shown
by `rankTwo_lift_sum_nonsplit`.
