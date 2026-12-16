# The two criteria at a prime

`Langlands.Ngo.Nonstandard.pairedGoodAt` proves both equivalences of
[`PairedGoodAtStatement`](PairedCharacteristic.md). Fix the common finite
action $\rho$ and a prime $p$. Put $w=|W_A|$ and let $d$ be the order of
the image of the action on $X_A$.

By [`pairedOrder`](PairedOrderProof.md) the values of $w$ and $d$ are the
same on side $B$. Thus the two `GroupGoodAt` clauses in `ρ.GoodAt p` reduce
to the single condition $p\nmid wd$. The remaining clause is equality of
the two $\mathbb Z_p$-spans. By [`padicComparison`](PadicComparison.md)
this is `GoodPrime ψ p`, which requires both intersection indices to be
prime to $p$. This first equivalence is independent of the field $k$.

Now suppose $\operatorname{char}k=p$. Using the first equivalence, combine
`GoodPrime` with the two `GoodCharacteristic` hypotheses to obtain
`GoodResidueCharacteristic ψ k`. The product test $p\nmid wd$ implies
$p\nmid d$ because a divisor of $d$ also divides $wd$.

Conversely, `GoodResidueCharacteristic` supplies the two height bounds and
`GoodPrime`. Applying [`weylOrderUnit`](../GoodCharacteristicProof.md) to
side $A$ shows that $w$ maps to a unit in $k$. Hence $p\nmid w$ by
`ringChar.spec`. If $p$ divided $wd$, primality would force $p\mid d$,
contrary to the separate monodromy hypothesis. This gives the product test
and completes the converse. Both directions use only the supplied action.
