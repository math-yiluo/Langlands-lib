# Integral Levi weights under elliptic induction

For a root datum action $m$ and a root set $S$, `leviWeights m S`
consists of the fixed integral weights pairing to zero with all coroots
for $S$. The two comparisons here follow from elementary properties of
the exponential and the canonical root form.

For a weight $x$, `expWeight x` is the dual point
$y\mapsto\exp(\langle x,y\rangle)$ with positive real values viewed in
$\mathbb C^\times$. For any positive integer $n$, its $n$th power belongs
to the fixed centre for $(m,S)$ exactly when $x$ belongs to
`leviWeights m S`. Indeed the transpose formula transfers the dual action
to the weight action, and the real exponential is injective. Thus an
inclusion of fixed centres of finite index gives equality of the weight
lattices. Raising points of the larger subgroup to the index lands in the
smaller one. Applied to a `RootInduction` this proves
`RootInduction.leviWeights_eq` for the original and endoscopic Levi data.

Suppose some element of the action has weight map $w$ satisfying
`IsLeviElliptic S w`. For a fixed weight $x$, the canonical root form
$B$ gives the invariant functional $B(x,-)$ by
`RootPairing.rootForm_weightMap_weightMap`. Hence $B(x,\alpha)=0$ for
each $\alpha\in S$. By symmetry and `rootForm_root_mul_pairing`,
$$
 B(\alpha,\alpha)\langle x,\alpha^\vee\rangle=2B(x,\alpha)=0.
$$
The strictly positive root length forces the coroot pairing to vanish.
Thus all fixed weights are Levi weights (`fixedWeights_eq_of_elliptic`).
This argument uses positivity only on individual roots.
