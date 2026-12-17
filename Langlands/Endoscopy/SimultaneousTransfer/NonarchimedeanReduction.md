# Nonarchimedean simultaneous transfer from the elliptic and Levi hypotheses

`Langlands.Endoscopy.SimultaneousTransfer.nonarchimedeanReduction` proves
[`NonarchimedeanReductionStatement`](Reduction.md). This is the conditional
reduction of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, I.4.11(i) and I.4.12, pp. 95–101
(`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
It works with the [fixed-measure diagram](../SimultaneousTransfer.md).
Applying the result to a twisted space requires verifying the matching,
comparison, filtration and elliptic hypotheses for that realization.

## The unique transfer

Fix a diagram $D$, rows $m$ and Levi layers $L$. Write $I$ for the source
orbital quotient and $S_e$ for the stable quotient at the top index of $e$.
For each elliptic datum $e$, existence of matches and stable determination
give a unique linear transfer $t_e\colon I\to S_e$ by
[`transferDescent`](TransferDescent.md). Form the map

$$
T\colon I\longrightarrow\prod_e S_e,\qquad (Tx)_e=t_e(x)
$$

by `LinearMap.pi`. Each projection of $T$ satisfies its matching equations,
which is exactly `D.Transfers m T`. If $S$ also transfers, the uniqueness
for $e$ gives $\operatorname{pr}_e\circ S=\operatorname{pr}_e\circ T$.
Evaluation at $x$ and extensionality in $e$ and $x$ give $S=T$. This
uniqueness holds among all maps satisfying the rows.

## From cuspidal classes to the whole image

Apply the comparison hypothesis to this $T$ to get an extended map $U$.
Its top coordinates are $T$, and its proper coordinates are transfers of
constant terms. Write $C$ for `D.cuspidal` and $C'$ for `D.cuspidalTarget`,
the product of the automorphism-fixed stable cuspidal spaces.
Two results supply the inputs at the bottom of the filtration.

* [`ellipticDetection`](EllipticDetection.md) gives $C\cap\ker T=0$. If
  $Tx=0$, all transfer rows vanish on a representative of $x$. Finite
  inversion then kills the orbital forms that detect zero on $C$.
* [`cuspidalGluing`](CuspidalGluing.md) gives $C'\subseteq T(C)$. Local
  comparison supplies compact support, local matches and cutoffs. Gluing
  over a finite cover yields one cuspidal class matching all selected rows,
  and stable determination identifies its image with the given family.

The proof obtains the three parts of `D.Image T` as follows.

1. [`filteredInjectivity`](FilteredInjectivity.md) uses coverage to deduce
   $Ux=0$ from $Tx=0$. Source grading and proper detection then force the
   constant terms of $x$ to vanish in descending degree. Now $x\in C$, so
   elliptic detection gives $x=0$.
2. [`filteredImage`](FilteredImage.md) proves $\operatorname{range}T=
   D.\mathrm{projected}$. Comparison makes $Ux$ a simultaneous family with
   projection $Tx$. Conversely, given a simultaneous family, the target
   leading condition, proper lifting and source grading allow subtraction of
   successive images under $U$ until every proper coordinate is zero. The
   remaining projection belongs to $C'$, so gluing lifts it under $T$.
3. [`filteredCuspidal`](FilteredCuspidal.md) uses the same inclusion
   $C'\subseteq T(C)$. For $x\in C$ the proper coordinates of $Ux$ vanish.
   Comparison gives zero relevant and irrelevant restrictions of $Tx$ and
   invariance of its entries, hence $Tx\in C'$. Thus $T(C)=C'$.
