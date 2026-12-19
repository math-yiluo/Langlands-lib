# A compact open test for induction in stages

The Jacquet functional of AGIKMS §1.8 involves an integral on a unipotent
group. For the reduction to a larger Levi in §2.3 one can test an induced
intertwiner on a section with compact support in the **outer** variable.
This module gives the elementary construction in the nonarchimedean
model of `InducedStep`. It does not require convergence of a Jacquet integral.

Let $Q=LU$ be the outer parabolic, $S$ a refinement, and $A$ a smooth
representation of the smaller Levi. Suppose $Y$ is a locally compact
subgroup and the map
$$
  y\longmapsto Qxy : Y\longrightarrow Q\backslash G
$$
is an open embedding. Given an inner section $\varphi$ and any neighborhood
$O$ of the identity in $Y$, `Refinement.exists_outerTest` produces a compact
open subgroup $W\subset O$ and a section $f$ of direct normalized induction
such that
$$
  (\operatorname{expand}f)(xy)=\mathbf 1_W(y)\varphi.
$$
This condition is `Refinement.IsOuterTest`. For an inner intertwiner $J$,
`IsOuterTest.induce` proves the same formula for the induced operator on
$f$ with $J\varphi$ in place of $\varphi$, by `slice_induce` and linearity.

The construction starts with a compactly induced local section at $x$ with
value $\varphi$. The normalized inducing representation of $Q$ is smooth by
continuity of the projection to $L$ and openness of the half character's
kernel. Local constancy gives a compact open subgroup inside $O$ on which
the prescribed value persists. Its image is compact and open in the quotient,
so `Induction.smoothQuotientCutoff` cuts down the section to this image.
Injectivity of the chart excludes every $y$ outside $W$. Finally the inverse
of `expand` supplies the required direct section. The open embedding is a
geometric hypothesis on the chosen cell.
