# Rotation of an integral branch by tame inertia

`Langlands.Ngo.Hitchin.rotatingBranch` proves
[`RotatingBranchStatement`](RotatingBranch.md) assuming
[`DiscBranchStatement`](DiscBranch.md). The latter supplies a clopen branch
through the given closed point $y$. Write $R=k[[t]]$, $K=k((t))$, $F$ for
the finite branch field over $K$, and $A$ for the integral closure of $R$
in $F$. The map $m$ from $\operatorname{Spec} A$ to the cover $Z$ and the
local ring structure on $A$ are those of the supplied branch.

## The degree equals the order of the stabilizer

Pull the nonempty étale open $U$ back along the projection from the base
change of the curve by the identity of $\operatorname{Spec} k$. This projection
is an isomorphism. Applying [`FormalDisc.laurent_mem`](DiscLaurent.md) to
the resulting nonempty open shows that the Laurent point maps into $U$.
Thus [`Branch.separable`](RotatingBranchSeparable.md) applies.

Choose an embedding $\alpha$ of $F$ into an algebraic closure of $K$.
Every such embedding $\beta$ determines a geometric point $P_\beta$ of $Z$
over the same Laurent point. Simple transitivity gives a unique deck element
carrying $P_\alpha$ to $P_\beta$. By
[`Branch.fixed_iff`](RotatingBranchEmbeddings.md), the elements obtained
this way form exactly the stabilizer $I$ of $y$.
[`Branch.degree`](RotatingBranchDegree.md) therefore gives $[F:K]=|I|$.

## Choice of generator

Now $n=[F:K]$ is nonzero in $k$ by the hypothesis on $I$. This is the only
order condition used. Apply `TameLaurent.coordinates`, choose a primitive
$n$-th root of unity $\zeta$ in $k$, and use `TameLaurent.generator` to
obtain an automorphism $\sigma$ of order $n$ sending the parameter $u$ to
$\zeta u$. Let $g$ carry $P_\alpha$ to $P_{\alpha\circ\sigma}$. Then $g\in I$.
For the restriction $\psi$ of $\sigma$ to $A$, `Branch.extend` gives

$$
 m\circ\operatorname{Spec}(\psi)=\tau(g)\circ m.
$$

`Branch.period` makes $n$ divide the order of $g$. By `Branch.generates`,
$h=g^{-1}$ has order $n$ and generates $I$. With this choice the right hand
side of the displayed equation is $\tau(h^{-1})\circ m$, as required by
[`HasRotatingBranch`](MarkedTameSheets.md).
