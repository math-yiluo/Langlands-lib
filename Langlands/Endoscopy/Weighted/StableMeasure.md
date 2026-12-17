# Rescaling centralizer measures

In [Halleck–Dubé, Remark 17.7, p. 173](https://arxiv.org/pdf/2611.26750v1#page=173),
measures on corresponding regular centralizers agree on sufficiently small
compact open subgroups identified by a local isogeny. A simultaneous rescaling
of those measures should affect both stable integrals in exactly the same way.
This module isolates that dependence at a single parameter. The formulas use
[Definition 16.1 and Proposition 16.3, pp. 149–150](https://arxiv.org/pdf/2611.26750v1#page=149)
and [Definition 16.5, p. 152](https://arxiv.org/pdf/2611.26750v1#page=152).

`LieSumData F` bundles the ambient group, its action on a finite dimensional Lie
algebra, a finite list indexed by the class type $C$ of points $y_c$, a unit test
set $U$, and the real measure and vertices used for Arthur's weight. It includes
the ambient Haar measure $dg$ and closedness of the stabilizers $T_c$. A choice
of `Measures` consists of right invariant Haar measures $dt_c$ on these groups
and measures $dν_c$ on $T_c\backslash G$ satisfying the quotient integral formula
for $dg$ and $dt_c$. In the application the points come from ordinary Levi
classes, the stabilizers are the rational centralizers, and $U$ is the integral
Lie lattice. The calculation works for arbitrary input points and test sets.

`LieSumData.value` forms the [normalized class sum](LieIntegral.md) with test
$1_U$ and the supplied class weights. `LieSumData.stableValue` uses a family of
such data indexed by the nodes of a [stable tower](StableTower.md). At every
node the input for the subtraction is the class sum with all weights equal to one.

Keep $dg$ and the real measures fixed. If $dt'_c=a\,dt_c$ for one $a>0$, then
`LieSumData.quotient_scale` proves $dν'_c=a^{-1}dν_c$ by the scaling rule for
compatible quotient measures, followed by cancellation of $a$.
`StableMeasureStatement` asserts the same factor $a^{-1}$ for the class sum
with any fixed weights and for every stable value when the same $a$ is used
at every node. This is a homogeneity statement. It does not assert that specific
measures correspond under an isogeny or that the integrands are integrable.
