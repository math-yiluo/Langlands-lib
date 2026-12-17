# Proof of the paired stable splitting identity

`Langlands.Endoscopy.Weighted.pairedSplitting` proves `PairedSplittingStatement` from
[the paired splitting module](PairedSplitting.md). For two presentations $P,Q$ of fixed
centers with images $R_{1,H}=P.\mathrm{lattice}\,H$ and $R_{2,H}=Q.\mathrm{lattice}\,H$ in
a common group $V$, it proves for every $L,A,B$

$$
 e_1(L,A,B)\,c_A\,c_B=c_L\,e_2(L,A,B),\qquad c_H=[R_{2,H}:R_{1,H}],
$$

where $e_1$ is `D.e P.center` and $e_2$ is `D'.e Q.center`. The arithmetic content is
the identity $c_Ac_B\delta_2=c_L\delta_1$ of the [statement page](PairedSplitting.md),
proved here by computing both relative indices at $L$ against one common sublattice.
No volume ratio enters.

## Two index lemmas

The private lemma `relIndex_sup_eq` proves, for subgroups $H\le K$ and $N$ of an
abelian group with $N\cap K\le H$,

$$
 [K+N:H+N]=[K:H].
$$

Let $\pi:V\to V/N$ be the quotient map. Mathlib's `AddSubgroup.relIndex_map_map`
identifies the left side with $[\pi(K):\pi(H)]$, and `AddSubgroup.relIndex_comap`
with $[K:\pi^{-1}\pi(H)\cap K]$. Here $\pi^{-1}\pi(H)=H+N$, and the modular law gives
$(H+N)\cap K=H+(N\cap K)=H$.

The private lemma `relIndex_sup_sup` proves, for $H_1\le K_1$, $H_2\le K_2$ and
$K_1\cap K_2=0$,

$$
 [K_1+K_2:H_1+H_2]=[K_1:H_1]\,[K_2:H_2].
$$

Mathlib's `AddSubgroup.relIndex_mul_relIndex` splits the left side along
$H_1+H_2\le K_1+H_2\le K_1+K_2$. The lemma `relIndex_sup_eq` evaluates the first factor
with $N=H_2$, since $H_2\cap K_1\le K_2\cap K_1=0$, and the second with $H=H_2$, $K=K_2$
and $N=K_1$, since $K_1\cap K_2=0$. All indices are Mathlib's `relIndex`, which is $0$
for an infinite index, so the lemmas hold without finiteness hypotheses.

## The main proof

Fix $L,A,B$ and write $d=d(L,A,B)$. By `LeviSpaces.d_map` the two splitting
determinants agree.

**The case $d=0$.** Both $e_1(L,A,B)$ and $e_2(L,A,B)$ are $0$ divided by an index,
so both sides vanish.

**The case $d\neq0$.** The hypothesis of the statement gives the complementarity
conditions `Complements` for $P$ and $Q$, and `LeviSpaces.d_ne_zero_iff` gives
$A,B\le L$. Thus, for $i=1,2$, $R_{i,A}\cap R_{i,B}=0$ and

$$
 \delta_i=[R_{i,L}:R_{i,A}+R_{i,B}]\neq0.
$$

`CenterPresentation.center_index` turns the index $[Z_{i,A}\cap Z_{i,B}:Z_{i,L}]$ of the
fixed centers in the definition of $e_i$ into $\delta_i$, so $e_i=d/\delta_i$.

For each $H$ put $I_H=R_{1,H}\cap R_{2,H}$. By Mathlib's `inf_relIndex_left` and
`inf_relIndex_right`,

$$
 c_H=\frac{[R_{2,H}:I_H]}{[R_{1,H}:I_H]},
$$

and the commensurability hypothesis at $A$ and $B$ makes the four indices of $I_A$
and $I_B$ nonzero. Let $C=I_A+I_B$. Then $C\le R_{i,A}+R_{i,B}\le R_{i,L}$, and
`relIndex_sup_sup` with `AddSubgroup.relIndex_mul_relIndex` gives

$$
 [R_{i,L}:C]=[R_{i,A}:I_A]\,[R_{i,B}:I_B]\,\delta_i\neq0 .
$$

So $C$ has finite index in $R_{1,L}$ and $R_{2,L}$. Then
`Nonstandard.relativeIndex_formula`, applied at $L$ with the commensurability
hypothesis at $L$, computes $c_L$ against $C$:

$$
 c_L=\frac{[R_{2,L}:C]}{[R_{1,L}:C]}
 =\frac{[R_{2,A}:I_A]\,[R_{2,B}:I_B]\,\delta_2}{[R_{1,A}:I_A]\,[R_{1,B}:I_B]\,\delta_1}
 =\frac{c_A\,c_B\,\delta_2}{\delta_1}.
$$

Substituting these expressions, the goal becomes

$$
 \frac{d}{\delta_1}\,c_A\,c_B=\frac{c_A\,c_B\,\delta_2}{\delta_1}\cdot\frac{d}{\delta_2}.
$$

The proof casts the indices to $\mathbb R$ and closes this identity with `field_simp`,
using that $[R_{1,A}:I_A]$, $[R_{1,B}:I_B]$, $\delta_1$ and $\delta_2$ are nonzero.
