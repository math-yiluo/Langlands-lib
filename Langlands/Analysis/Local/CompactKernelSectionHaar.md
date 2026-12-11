# Haar measure of a compact section multiplied by kernel subgroups

For a group homomorphism \(p:G\to D\), `Langlands.Haar.kernelSectionProduct`
is the set \(JC\) of products of elements of a subgroup \(J\leq\ker p\)
with elements of a set \(C\subseteq G\).

Suppose \(G\) is a Hausdorff topological group, \(C\) is compact, and \(p\)
is injective on \(C\). For compact open subgroups \(J,K\) of the kernel,
`Langlands.Haar.measure_kernelSectionProduct_cross` gives
\[
\mu(JC)\,\eta(K)=\mu(KC)\,\eta(J)
\]
for left invariant Borel measures \(\mu\) on \(G\) and \(\eta\) on \(\ker p\).

The proof uses the common subgroup \(L=J\cap K\). When \(L\leq J\), the
finite left coset decomposition of \(J\) gives a decomposition of \(JC\)
into translates of \(LC\). Applying \(p\) to an equality of two products
recovers the section element by injectivity, and cancellation recovers the
coset. Each piece is compact and has the same mass by left invariance.
The resulting formulas for \(JC\) and \(KC\) use the same subgroup indices
as the kernel measure formulas in `CompactOpenIndexHaarProof`.
