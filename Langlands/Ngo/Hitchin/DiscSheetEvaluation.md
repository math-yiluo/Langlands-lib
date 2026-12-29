# Evaluating a point parameter on a translated sheet

Write $O=k[[t]]$ and $K=k((t))$. For an $O$-algebra $B$, `branchTest`
regards $\operatorname{Spec} B$ as a scheme over $X$ via the coordinate
disc $D=\operatorname{Spec} O$. Given a field $F$ over both $B$ and $K$
with compatible maps from $O$, `branchRestriction` and `genericPoint` map
$\operatorname{Spec} F$ to $\operatorname{Spec} B$ and to the punctured
disc respectively. `generic_to_disc` identifies the two composites to $D$.

## Rotation over the puncture

For a $K$-automorphism $\theta$ of $F$, `branchRotation` is the map induced
by $\theta$ on the field test. It fixes `genericPoint` since $\theta$ fixes
$K$. Under `branchRing`, the canonical map from global sections to $F$,
`rotation_ring` computes the pullback as $\theta$ by naturality of
`Scheme.ΓSpecIso`. If an $O$-endomorphism $\psi$ on $B$ commutes with
$\theta$ via $B\to F$, restriction intertwines their spectrum maps.
Consequently, if precomposing a lift $m\colon\operatorname{Spec} B\to Z$
by $\operatorname{Spec}\psi$ translates it by $\tau(h^{-1})$, `rotation_lift`
gives the same translation of the generic lift under rotation.

## The ideal and the unit have the same equation

Suppose $p\colon Z\to X$ is finite and $x$ satisfies `IsParameter` at the
closed point $y$ for the restriction of units $E$. Take the equation $s$
on $D\times_X Z$ supplied by `IsParameter`. For $g$ in the acting group
write $m_g=\tau(g^{-1})\circ m$. The map $s_g$ called `branchSheet` has
projections to the disc and to $Z$ given by the structure map and $m_g$.
For the pullback $a_g=s_g^*s\in B$, `branch_parameter` proves both

$$
 m_g^{-1}\mathcal I_y\cdot\mathcal O_{\operatorname{Spec} B}=(a_g)\quad\text{on }\operatorname{Spec} B,
 \qquad x_g=\operatorname{image}_{B\to F}(a_g)\quad\text{in }F,
$$

where $x_g$ is the underlying field element of `loopValues` at $g$ and
$\mathcal I_y$ cuts out the reduced point. For the first equality,
`branchSheet_snd` gives the composite to $Z$. Pulling back the principal
ideal of $s$ along $s_g$ and taking global sections gives `branchIdeal`
under the affine identification with $B$. Finiteness of $p$ ensures that
$D\times_X Z$ is affine.

For the second equality, naturality of $E$ and the punctured-disc equality
in `IsParameter` express the evaluated unit as the pullback of $s$ along
the generic sheet. By `deckSheet_restrict` and `generic_to_disc`, this map
is the restriction of $s_g$ to the field test (`generic_sheet`). Naturality
of `Scheme.ΓSpecIso` then gives the image of the very same $a_g$ in $F$.
