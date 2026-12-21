# Twisted hyperspecial cosets and the identity twist

`Langlands.Stabilization.Conventions.hyperspecial` proves
`HyperspecialStatement` from `Langlands.Stabilization.Conventions.Hyperspecial`.

Let $d$ be the chosen rational point of the twisted space and let
$\delta=\operatorname{ad}_d$. For a pinned level with integral points $K$
preserved by $\delta$, choose origin $1$ in the chart $x\mapsto xd$.
The left and right images of $K$ are then $K$ and $\delta(K)$.
The assumed stability identifies them. Compactness and
openness of $K$ follow from the local-field theorems for integral
points of the model. The inner automorphism at $1$ is the identity, so
the correction hypothesis for $\delta$ gives exactly the condition
at this origin. This is `mwHyperspecial_of_stable`.

The map induced by the identity isomorphism on rational points is the
identity, giving the equality with `TwistedSpace.ordinary`. For the
identity twist, `PinnedLevel.correctable_refl` takes $t=1$ and uses
`SplitPinning.Iso.refl` for the identity pinned isomorphism. The base
change of the identity and conjugation by $1$ both act by the identity. Thus
any pinned level supplies an ordinary coset. Conversely a witness to the
coset condition contains a pinned level.
For any twist, the pinning torus of the resulting level is split and
maximal over the inertia fixed field. Combined with quasi-splitness
this gives `groupUnramified`.

This is a direct argument with the geometric conditions of C. Mœglin and
J.-L. Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1
(2016), I.6.1, printed p. 156, (2), (a), (b) and (4), in the integral
pinning formulation of the statement module.
`moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`.
