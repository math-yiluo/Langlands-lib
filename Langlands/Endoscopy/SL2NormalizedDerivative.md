# Normalized Jacquet lines on SL₂

Let $F$ be a nonarchimedean local field. Write $B=TN$ for the upper Borel of
$\mathrm{SL}_2(F)$ and $t_a=\operatorname{diag}(a,a^{-1})$.
For a representation $U$, `normalizedJacquetAction` twists the action on
$U_N$ by the inverse of the same `halfModulus` used in
[the normalized principal series](SL2Model.md). Conjugation by $t_a$ on
$N$ multiplies the additive coordinate by $a^2$. Thus the positive half
modulus is $|a|$. The lemma `halfModulus_upper_zero` identifies the value
in the induction model with `TateRecovery.absPower a 1` by the real
exponential and logarithm identities.

For a quasicharacter $\chi$ of $F^\times$, `normalizedWeight` is the
intersection over $a$ of the ordinary $\chi(a)$-eigenspaces of this
normalized action of $t_a$. In general an ordinary weight space need
not measure a composition multiplicity. The point of the split calculation
is that the weight space fills the module.

## A split principal series

Assume [BruhatJacquetStatement](SL2BruhatJacquet.md) and suppose
$I(\chi|\cdot|^s)=V\oplus W$ with $V,W$ nonzero subrepresentations.
The result `jacquetLine_of_isCompl` gives a one-dimensional $V_N$
with unnormalized character $\chi(a)|a|^{s+1}$. Interchanging the
summands gives the same assertion for $W_N$.

1. A nonzero section has a nonzero value at some $g$. Right translation
   by $g$ gives a section in the same subrepresentation with nonzero value
   at the identity (`exists_section_one_ne_zero`).
2. Evaluation at the identity descends to a functional on $I_N$ by the
   Bruhat hypothesis. The equivariant projection onto $V$ induces a
   surjection $I_N\to V_N$ by lifting representatives. A section of $W$
   from step 1 has nonzero class in the kernel, as witnessed by evaluation.
3. Pulling evaluation back along $V_N\to I_N$ gives a nonzero functional
   by step 1 for $V$. Since $\dim I_N=2$, the quotient $V_N$ has
   dimension exactly one. Its functional is injective, so covariance of
   evaluation determines the action of every $t_a$. This argument uses
   no exactness theorem for general subrepresentations.

At $s=0$, `normalizedWeight_of_isCompl` gives the following dimensions,
with each weight space equal to the whole space of coinvariants.

| Representation | Dimension of the normalized $\chi$-weight space |
| --- | --- |
| $I(\chi)$ | $2$ |
| $V$ | $1$ |
| $W$ | $1$ |

Indeed each inclusion intertwines the actions on coinvariants. Every
class in $I_N$ is represented by a sum of vectors from the two summands.
Consequently $t_a$ acts on all of $I_N$ by the same scalar $\chi(a)|a|$
before normalization. Multiplying by $|a|^{-1}$ gives the asserted
common eigenvalue. This argument uses the splitting to rule out a
nontrivial extension between the equal characters.

## Relation to the derivative

The motivation is Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local
intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
Definition C.2.1 on p. 167 and Remark C.4.6 on pp. 176–177.
For $\mathrm{Sp}_2=\mathrm{SL}_2$ the residual group $\mathrm{Sp}_0$
is trivial, so a scalar $\chi$-action in dimension $n$ contributes $n$
copies of the trivial residual member to the first derivative. The
divisor is $1!$. In characteristic zero and odd residue characteristic
the splitting posited in [QuadraticSplitStatement](SL2QuadraticSplit.md)
for a nontrivial quadratic $\chi$ would give the two required nonzero
complements. The calculation here assumes the splitting and the Bruhat
input. It makes no packet or temperedness assertion.
