# Proof of the product formula for local realizations

The theorem `rationalWeil` proves [the product formula for a rational
pairing](RationalWeil.md). Since \(2\) is invertible in \(k\), choose
an orthogonal basis \((b_i)\) by the orthogonal basis theorem for
symmetric bilinear forms. If \(B(b_i,b_i)=0\), orthogonality makes
\(b_i\) orthogonal to all of \(V\), contrary to nonsingularity.
Thus the [diagonal product formula](WeilProductProof.md) applies to
\(d_i=B(b_i,b_i)\).

The local component evaluated as a complex character is the original
adelic character evaluated on the adele supported at that place. Hence
the diagonal formula identifies the coordinate product \(c_v\) with
the Weil index of the diagonal phase on \(k_v^n\). This phase has second
degree, so its index has norm one. The same identification gives the
exceptional set and every finite product in the conclusion.

To compare with \(E\), extend the basis to \(k_v\) and send it through
\(e\), obtaining \(a_i=e(1\otimes b_i)\). The assumption on \(C\) gives
the full matrix \(C(a_i,a_j)=B(b_i,b_j)\) in \(k_v\).
Expanding both variables in the basis \(a\) eliminates the off-diagonal
terms and gives \(C(z,z)=\sum_i d_i z_i^2\).
The coordinate isomorphism is an additive homeomorphism since both
spaces have their module topologies. The local field and finite dimension
give compact open exhaustion and the required countability and separation
properties. Pulling the diagonal phase back by this isomorphism preserves
[second degree and the Weil index](../../Theta/WeilIndex/Defs.md),
which identifies the local phase on \(E\) with the same constant \(c_v\).
