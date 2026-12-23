# Continuity of an auxiliary identification

In Mœglin–Waldspurger, vol. 1, I.2.5, p. 38, the function
$\widetilde\lambda_{12}$ on the fibre product transforms by the
character $\lambda_{12}$. In group coordinates `Glue.Equivariant` asks
that matching pairs be closed under $(a,b,p)\mapsto ab^{-1}p$ applied
componentwise and that the weight $w$ preserve this operation. Indeed,
the translation carrying the second pair to the first acts on the
weight by the ratio of their weights. This formulation works for
different choices of torsor origins. It is preserved by interchanging
the two spaces and inverting the weights.

Under this hypothesis `Glue.homeo` gives the [auxiliary identification
of tests](ArchAuxiliary.md) as a continuous complex linear equivalence.
Here is the argument for the analytic assertion.

Choose a local lift $s$ at the identity of the second group. Put
$$
t(y)=s(1)s(y^{-1})^{-1},\qquad
c(y)=w(s(y^{-1}),y^{-1})/w(s(1),1).
$$
Both are differentiable at $1$ and take value $1$ there. If
$g(q)=w(p,q)f(p)$ for matching pairs, the ternary law gives locally
$$
 g(y^{-1}q)=c(y)w(p,q)f(t(y)^{-1}p).
$$
The product and chain rules thus relate $D_X g$ to
$D_{d_1t(X)}f + d_1c(X)f$. The direction and scalar here are independent
of the matching pair and the input function.

For a family of inputs with jointly continuous derivatives, induction
on a word in the second Lie algebra now produces a family of inputs with
the same continuity property related to the differentiated outputs.
To get joint continuity of their values at any point, use the smooth
local lift and weight there. The image under the base homeomorphism of
each compact support bound bounds the output supports downstairs.
The [continuity criterion](ArchTestFamily.md) applies, and the same
proof works for the inverse.
