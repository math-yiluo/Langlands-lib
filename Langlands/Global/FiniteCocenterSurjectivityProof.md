# Surjectivity onto the cocenter at the finite places: proof

`Langlands.Global.finiteCocenterSurjectivity` proves
[`FiniteCocenterSurjectivityStatement`](FiniteCocenterSurjectivity.md): for a connected
reductive group $G$ over a number field $F$ with simply connected derived subgroup $D$, and the
fppf quotient $q : G \to C$ by $D$ onto a torus, the map $G(F_v) \to C(F_v)$ is surjective at
every finite place $v$.

The proof base changes $q$ to the completion $F_v$ and applies the local result
[`affinePointsTarget_surjective_of_simplyConnected_kernel`](../GroupScheme/SimplyConnected/LocalQuotientSurjectivity.md),
which is the exact-sequence argument with Kneser's vanishing of $H^1(F_v, D)$ recalled in the
statement's Markdown.

## The quotient map over $F$

As in the proof of `Langlands.Endoscopy.LocalDuality.cocenterH1`: the total space of $G$ is affine
because $G$ is reductive, and that of $C$ by `SplittingAssembly.isAffine_of_isTorus`. The image of
$d$ is represented by $d$, so `smooth_of_smooth_kernel` makes $q$ smooth, $D$ being smooth; $q$ is
surjective by the definition of an fppf quotient; and its kernel is isomorphic to $D$
(`kernelIso`), hence simply connected (`GroupScheme.IsSimplyConnected.of_iso`).

## Base change to $F_v$

The completion $F_v$ (`FiniteCompletion F v`) is given the valuative relation
`FiniteCompletion.valuativeRel v` of its valuation, for which it is a nonarchimedean local field
(`FiniteCompletion.isNonarchimedeanLocalField`). Let $b : \operatorname{Spec} F_v \to
\operatorname{Spec} F$ and let $q_v$ be the base change of $q$ along $b$
(`GroupScheme.baseChange`). Then:

- $q_v$ is smooth and surjective, since both properties are stable under base change
  (`MorphismProperty.overPullbackMap`);
- the total spaces of the base changes of $G$ and $C$ are affine, being pullbacks of affine
  schemes along a morphism of affine schemes;
- the kernel of $q_v$ is simply connected: the base change of the kernel of $q$ is simply
  connected by `isSimplyConnectedFieldExtension`, and it is isomorphic to the kernel of $q_v$ by
  `kernelBaseChangeIso`.

So the local result shows that $q_v$ is surjective on $F_v$-rational points.

## Back to $F$

The base-change comparison `affinePointsBaseChangeMulEquiv F F_v F_v` identifies the points of a
group scheme over $F$ with values in $F_v$ with the $F_v$-rational points of its base change, and
it commutes with homomorphisms (`affinePointsBaseChangeMulEquiv_target`). Given $y \in C(F_v)$,
choose a rational point $x$ of the base change of $G$ that maps to the image of $y$; the point of
$G(F_v)$ corresponding to $x$ then maps to $y$, because the comparison for $C$ is injective.
