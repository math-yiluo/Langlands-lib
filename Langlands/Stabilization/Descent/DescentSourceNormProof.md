# The kernel of the source orbit norms

`Langlands.Stabilization.Descent.descentSourceNorm` proves
[`DescentSourceNormStatement`](DescentSourceNorm.md). For a frame over a
number field \(F\), write \(T\) for the source torus, \(q\) for `conorm`
and \(\theta\) for `twist`. All points below are over \(\overline F\).
The simultaneous kernel is
\[
  \{t \in T : (N\alpha)(q(t))=1\text{ for every absolute root }\alpha\}
   = \{z\,y/\theta(y) : z\in\texttt{centre A},\ y\in T\}.
\]

Mœglin and Waldspurger use the forward implication in *Stabilisation de
la formule des traces tordue*, vol. 1, III.6.2, proof of (4), p. 381.
There they first identify the endoscopic roots with the orbit sums in a
setting where every root has type 1. The calculation here starts with
the orbit sums themselves and applies to all root types. It yields
geometric factors, with no assertion of rationality.

## One period

In `norm_product`, `a.norms.1` identifies the pullback of `a.normRoot`
along \(q\) with the sum over one period of the root \(\alpha\). Evaluation
turns this sum into a product by `GeometricRoot.value_sum_range`. The
action on characters is pullback by \(\theta^{-1}\), so `value_iterate`
and `inverse_twist` give
\[
 (N\alpha)(q(t))=\prod_{j=0}^{d_\alpha-1}\alpha(\theta^{-j}t),
 \qquad d_\alpha=\texttt{a.toRoot.period}.
\]
A fixed root contributes once. The endoscopic root scale plays no role.
In a geometric root datum `g`, the permutation \(\sigma\) satisfies
\(\alpha_{\sigma i}=\alpha_i\circ\theta^{-1}\). By `g.norm_normsOf`,
`norm_cycle` expresses the same product as the product of the values
\(\alpha_{\sigma^j i}(t)\) over the minimal period of \(i\).

## Constructing the twisted difference

Suppose all the norms are one and put \(a_i=\alpha_i(t)\). The lemma
`cycle_quotient` chooses a representative in each cycle and, for each
\(i\), a length \(n_i\) taking \(i\) to that representative. Put
\[
 P_i(m)=\prod_{k=0}^{m-1} a_{\sigma^k i},\qquad b_i=P_i(n_i).
\]
Since one circuit has product one, \(P_i\) is periodic with the cycle
length. The paths of lengths \(n_i\) and \(1+n_{\sigma i}\) from \(i\)
end at the same representative. Reducing these lengths modulo the
period gives equal remainders, since the indices before the first
return are distinct. Thus \(b_i=a_i b_{\sigma i}\).

`match_simple` restricts the tuple \(b\) to the simple system
`g.twist.signBase`, which is stable by `signBase_stable`.
The simple roots are linearly independent over \(\mathbb Z\).
In `prescribe` they form a basis of their span, so assigning them the
values \(b_i\) defines a homomorphism on that span. Divisibility of
\(\overline F^\times\) gives Baer's extension property, extending this
homomorphism to the full character lattice. The torus splits over
\(\overline F\), so `EquivariantCharacterValueDescent.exists_characterValue_eq`
and `Lie.affineBaseChangeEquiv` give a point \(w\) with these simple
root values.

Set \(y=(\theta^{-1}w)^{-1}\). Then for every simple root,
\[
  \alpha_i(y/\theta(y))=\alpha_i(w/\theta^{-1}w)
     =b_i/b_{\sigma i}=\alpha_i(t).
\]
Consequently \(z=t/(y/\theta(y))\) has value one under each simple
root. In `central_of_simple` the kernel of evaluation at \(z\), written
additively with `evAdd`, contains their integral span and hence every
root by `root_mem_span_int`. The theorem `centralRootKernel` gives
`IsCentralPoint` for the image of \(z\) in the ambient group.

## The centre and the converse

`mem_centre` identifies this scheme-theoretic condition with membership
in `centre A`, the preimage of the centre of the ambient group of
geometric points. It uses `InnerFormTransport.commute_of_isCentralPoint`
and the converse `InnerFormCochain.isCentralPoint_of_commute` for a
connected reductive group.

Conversely, `conorm_twist` gives \(q(z\,y/\theta(y))=q(z)\). If \(z\)
belongs to `centre A`, `centralRootKernel` makes each absolute root
value at \(z\) equal to one. In `central_norm`, `g.orbitOf_idx` writes
any given orbit root in the indexed form of `norm_cycle`, so every
factor of its product is one.
