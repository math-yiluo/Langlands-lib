# Why the relative index in Waldspurger §6.3 reverses

`Langlands.Endoscopy.Nonstandard.annihilatorIndex` proves
[`AnnihilatorIndexStatement`](AnnihilatorIndex.md). Let $S_1,S_2$ be
commensurable subgroups of a finite free abelian group $X$. Write $K(S)$
for the complex characters of $X$ trivial on $S$, and put $K_i=K(S_i)$.
For any subgroup $D$ contained in both $K_i$ and of finite index in each,
write $i_j=[K_j:D]$. The theorem gives

$$
 i_2^{-1}i_1=\frac{i_1}{i_2}=[S_2:S_1]=[S_1:S_2]^{-1}.
$$

In Waldspurger, *À propos du lemme fondamental pondéré tordu*, §6.3,
p. 170, the first index in (20) occurs inverted. The last paragraph on
that page identifies its numerator with $K_2$ and the other numerator
with $K_1$. This accounts for the order on the left. The right side is
the correction to the first display on p. 171 in *Errata*, 3 November
2009, §1, p. 1. The [statement page](AnnihilatorIndex.md) records the
sources and the identification of the groups. The argument below works
with any such $D$ without identifying it geometrically.

## Two ways to count the same cosets

Put $I=S_1\cap S_2$. Commensurability makes both $[S_j:I]$ finite.
For each inclusion $I\le S_j$, [the restriction theorem](AnnihilatorQuotient.md)
`annihilatorQuotient` gives $K_j\le K(I)$ and

$$
 [K(I):K_j]=\#\operatorname{Hom}(S_j/I,\mathbb C^\times)=[S_j:I].
$$

The local lemma `tower` applies `Subgroup.relIndex_mul_relIndex` to
$D\le K_j\le K(I)$. Computing $[K(I):D]$ along both chains gives

$$
 i_1[S_1:I]=[K(I):D]=i_2[S_2:I].
$$

The lemmas `AddSubgroup.inf_relIndex_left` and `AddSubgroup.inf_relIndex_right`
write $[S_1:I]$ as `S₂.relIndex S₁` and $[S_2:I]$ as `S₁.relIndex S₂`.
After casting to $\mathbb Q$, `div_eq_div_iff` uses the nonzero denominators
$i_2$ and $[S_1:I]$ to give

$$
 \frac{i_1}{i_2}=\frac{[S_2:I]}{[S_1:I]}.
$$

Only the finite index of $D$ in $K_2$ is needed for this division.
By the [definition of `relativeIndex`](LatticeCoefficient.md), the last
quotient is `relativeIndex S₂ S₁`. Interchanging the arguments exchanges
the numerator and denominator, so `inv_div` gives the final equality.
