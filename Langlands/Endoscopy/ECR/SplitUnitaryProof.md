# Proof of the two branch formulas

`Langlands.Endoscopy.ECR.splitUnitary` proves
[`SplitUnitaryStatement`](SplitUnitary.md) for a unitary line with
commutator coefficient two, restriction of the old pairing, a two-term
first induction and the two reciprocity bounds. The numerical question
comes from AGIKMS v3, Remark C.4.6, pp. 176–177, with the divided powers of
Definition C.2.1 on p. 167.

## Persistence of the branches

`continueMember` starts with a parameter containing $P=2(b,1)$. For each
basis vector $[t]$ the identity $FA[t]=AF[t]+2[t]$ forces $A[t]\ne0$ by
evaluation at $t$. Choose a nonzero coefficient. `PairRestriction` gives
a tempered label with parameter $\phi_t+P$ and the old values at all
previous generators. Since $P\leq\phi_t$, `UnitaryLine.repeated` says
that this label accounts for all of $A[t]$. Induction gives a single basis
vector after any number of further inductions, preserving the original values.

`continueSplit` applies this argument after selecting the first summand $x$
from $A[r]=[x]+[y]$. Its parameter is $\phi_r+P$ by `PairRestriction.member`.
Thus after $l$ additional inductions the parameter is $\phi_r+(l+1)P$.
The count of $(b,1)$ in $\phi_r$ is zero or one, so the new half-count
rounded down is $l+1$. `UnitaryDerivative.after_split` gives the ordinary
Jacquet power of that order on the branch as $(l+1)!\,2^l[r]$. Applying
$F$ again gives zero since $r$ is reduced. Interchanging $x$ and $y$
gives the second branch.

## Distinctness and the whole induction

For general $FA=AF+c$, induction in `UnitaryDerivative.inductionPower` gives

$$F A^{n+1} v=A^{n+1} Fv+(n+1)c A^n v.$$

When $Fv=Fw$, $c>0$ and $A^{n+1}v=A^{n+1}w$, cancellation in each natural
coefficient gives $A^n v=A^n w$. Iterating proves `UnitaryDerivative.eq_of_pow_eq`.
Here `UnitaryDerivative.split` gives $F[x]=F[y]=[r]$. Equality of the two
continued members would imply $[x]=[y]$, contrary to the distinct initial
labels and injectivity of $j$. Additivity gives the two-term decomposition
of $A^{l+1}[r]$, and `UnitaryDerivative.whole` computes the coefficient
$(l+1)!\,2^{l+1}$ on that entire class. The proof is conditional throughout.
