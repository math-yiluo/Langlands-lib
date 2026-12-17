# Normalized operators on pinned pullbacks

`PinnedValueStatement` states the transport of normalized values used twice
in the left rectangle of AGIKMS, Theorem 3.4.2, pp. 71–72. It treats the
operator on the full refined induction before restricting its codomain to
an image.

`IsNormalizedTo` expresses the usual normalized value with a named target.
The shape, representation list and parameter of that target must equal the
permuted ones. The definition compares the operator with the regular
value by `inducedCast` for those equalities. In particular the target
identification introduces no scalar. This permits the first order in §3.3
to appear directly as the target when the source is the second order.

Let \(A\) be such a value for \(\sigma\) on irreducible admissible tempered
blocks at any complex parameter where the value exists. The continuous
field involution must fix the additive character, with a common self-dual
measure. The conclusion gives a normalized value \(A_\theta\) for
\(r\sigma r\), where \(r\) reverses the block indices. The inducing data
on both sides are pulled back by the pinned twists and the parameters
are negated and reversed. For the pointwise pullbacks \(P,Q\) on the
source and target respectively, the equality is
\[
 A_\theta(P f)=Q(Af)
\]
for every section \(f\).

The general formulation comes from the integration formula on the
convergence chamber. The pinned twist transports the signed representative
by Lemma 3.2.1, p. 66, and transports the integration quotient with its
inversion measure. The reflected inversions have unchanged parameter
differences and pair factors. Thus the change of variables applies with
the same normalization. Continuation by the invertible substitution
\(s_i\mapsto -s_{ri}\) explains the assertion at regular values outside
the chamber.
