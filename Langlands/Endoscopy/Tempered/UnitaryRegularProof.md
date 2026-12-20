# Proof of the unitary half-trace calculation

`Langlands.Endoscopy.UnitaryRegular.unitaryRegular` proves
`UnitaryRegularStatement` for the splitting of
[Atobe et al., Appendices A.3 and D.5](https://arxiv.org/abs/2410.13504v3).

Write $a^*$ for the reversed index and number rows and columns from zero.
Evaluating the Lie algebra equation at $(a,b^*)$ gives
$$c(X_{ba})(-1)^b+(-1)^a X_{a^*,b^*}=0.$$
For adjacent indices the signs are opposite, so conjugating an entry
of the first superdiagonal gives the entry in reversed position. For a
matrix supported on this superdiagonal the remaining equations vanish.
This gives the equivalence for `upper`. The entry equation also passes
to the transpose because both signs square to one. Taking every coefficient
to be one gives `opposite` in the Lie algebra.

Induction on $k$ shows that the $(i,j)$ entry of $Y^k$ is one if $i=j+k$
and zero otherwise. At $k=N$ this gives zero everywhere, and at $k=N-1$
it gives a one in the lower left corner. Expanding the trace against
the matrix units in $Y$ gives the sum of the first superdiagonal of $X$.
Reversing the sum shows that it is fixed by $c$. The quadratic trace
formula `Langlands.GroupScheme.SU3Root.algebraMap_trace`, which gives
$\operatorname{Tr}_{E/F}(x)=x+\bar x$ in $E$, and the uniqueness of the
nonidentity automorphism, `Langlands.GroupScheme.SU3Root.conjugation_unique`,
then give twice that sum. Division by two, which is legitimate in
characteristic zero, gives the asserted pairing.
