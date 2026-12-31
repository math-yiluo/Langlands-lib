# Frobenius reciprocity at a positive Jacquet entry

Write $Y=D.\mathrm{seg}(\rho,d)$, $F=\mathrm{jac}(\rho,d)$ and $[p]$ for the
basis vector of a table label $p$. For $Y$ irreducible and supercuspidal of
positive rank, `starTableLift` proves the `lift` clause of
[`CuspidalDerivative`](../Packet/CuspidalDerivative.md) under the hypotheses of
[`StarTableLiftStatement`](StarTableLift.md). Given $F[p]\ne 0$, it finds one
label $q$ satisfying both $[q]\le F[p]$ and $[p]\le I[q]$.

## Choosing a quotient

For $p=(H,\pi)$ choose $(H',a)$ in the support of $F[p]$. Its coefficient is a
positive natural number. By `TableJacquetData.Actual` this coefficient would
be zero if the table had no Levi at $(H, D.\mathrm{rank}(\rho), H')$. Thus a
Levi $L$ is present and the coefficient counts the factors of the normalized
Jacquet module $r_P A$ isomorphic to the pullback of $Y\boxtimes A_a$.
Here $A$ is the model of $\pi$ and $A_a$ is the residual model of $a$.

A composition factor need not itself be a quotient. The second clause of
`L.LiftConditions` gives admissibility of $r_P A$. With the positive count,
positive rank, irreducibility and supercuspidality of $Y$, this allows
[`starTableQuotient`](StarTableQuotientProof.md) to give a surjection

$$r_P A\twoheadrightarrow C,\qquad C=L.\mathrm{equiv}^{*}(Y\boxtimes A_b)$$

and positivity of every actual multiplicity of $C$ in $r_P A$. The residual
class $b$ may differ from $a$, but belongs to the same group $H'$. Applying
`Actual` again at $q=(H',b)$ gives $(F[p])(q)>0$.

## Passing to normalized induction

`StarTableLift.positive` shows that the surjection is nonzero. Choose nonzero
vectors in the irreducible factors $Y$ and $A_b$. Their pure tensor is
nonzero by `TensorMultiplicity.tmul_ne_zero` and has a preimage.

The first clause of `L.LiftConditions` gives unimodularity of the closed
unipotent subgroup. The proof uses the inverse of
[`FrobeniusAdjunction.normalizedFrobeniusEquiv`](../../Representation/Aubert/General/NormalizedFrobeniusAdjunction.md)
for the same decomposition and closed subgroup to pass from
$\operatorname{Hom}_M(r_P A,C)$ to $\operatorname{Hom}_{G_H}(A,i_P C)$.
The two conversions between intertwiners and smooth morphisms and the
reciprocity map are linear equivalences, so the resulting intertwiner into
`TableLevi.induced` is nonzero.

Since $A$ is irreducible, this map is injective.
`SimpleMapMultiplicityDetectionProof.positive_of_simple_map` uses this fact
with the Jordan–Hölder count supplied by `ActualInduction` to give
$(I[q])(p)>0$. Both counts use the same $L$ and $b$. Applying
`Finsupp.single_le_iff` to the two positive coefficients gives the claimed
inequalities.

This is the one-step implication from nonvanishing to an embedding after
Definition C.2.1 of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining
relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3.
Compare the normalized reciprocity formula in §C.1 and the quotient argument
in the proof of Lemma C.2.2 (`agikms-2410-13504-v3`, `2410.13504.tex`, SHA-256
`079265be1b1cce78d8e80a00ea4e9fd1647486b80f26bd938d09a6b9bf850a6b`,
lines 12270–12285, 12368–12384, 12403–12405 and 12430–12446).
The one-step proof requires no assumption on conjugate self-duality.
