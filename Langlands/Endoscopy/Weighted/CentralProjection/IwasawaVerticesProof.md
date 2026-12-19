# Comparison of projected Iwasawa vertices

`iwasawaVertices` proves [`IwasawaVerticesStatement`](IwasawaVertices.md)
for the supplied families of decompositions. The height convention comes
from Waldspurger, *À propos du lemme fondamental pondéré tordu*, §2.3,
p. 123. Invariance under a left Levi factor occurs on p. 146, in the
change of variables used for the comparison in §5.7, pp. 157–158.
Here the weight is the [volume of the convex hull](../ArthurWeight.md).
The proof works directly with that volume and leaves its identification
with the value of a \((G,M)\)-family separate.

## Computing a vertex

Write \(H_M(m)=(\texttt{localHeight}\ M\ m).\texttt{toAdd}\), so that
\(H_M(m)(\chi)=\log |\chi(m)|_F\). For each index \(p\), write \(P_p\)
for the closed subgroup and \(r_p\) for its continuous projection to
\(M(F)\). The intersection \(P_p\cap K\) is compact, so its image under
\(r_p\) is a compact subgroup. By `compactSubgroup_le_rationalCommonNormKernel`
every rational character has norm one on this image. Its height is
therefore zero, expressed as the identity in the multiplicative target
of `localHeight`.

If \(g=ak=bk'\) with \(a,b\in P_p\) and \(k,k'\in K\), then
\(b^{-1}a=k'k^{-1}\in P_p\cap K\). Thus the chosen factor \(b\)
can be replaced by any such \(a\) in the formula for the raw vertex

\[
R_p(g)=\pi(-H_M(r_p(a))).
\]

The same \(a\) works after right multiplication by any element of \(K\).

## Descent and volume

For \(m\in M(F)\), the retraction property gives
\(R_p(\iota(m)g)=\pi(-H_M(m))+R_p(g)\). The added term is independent
of \(p\). Since \(T\leq\operatorname{im}(\iota)\), the representative
chosen for \(Tg\) differs from \(g\) by such a left factor. Hence the
translated family is given by

\[
Y_p(Tg)=R_p(g)-R_{p_0}(g).
\]

It is right \(K\)-invariant by the raw formula. For each fixed \(g\),
[`weightTransport`](../WeightTransportProof.md) with the identity linear
equivalence, both scale factors one and translation \(-R_{p_0}(g)\)
gives equality of its weight with the weight of the raw family.

## Comparing two families

Use primes for the second family. If \(h=bk\) is a decomposition there,
compatibility gives a decomposition \(j(h)=j(b)j(k)\) in the first family
with \(r_p(j(b))=l(r'_p(b))\). By `localHeight_restrict`, the height of
\(l(n)\) is the height of \(n\) composed with character restriction along
\(l\). Applying the assumed identity for \(\pi,\pi'\) and the real linear
equivalence \(e\) gives \(R_p(j(h))=e(R'_p(h))\).
Subtracting the base vertex cancels the translation from any further
left factor \(a\in\operatorname{im}(\iota)\), giving

\[
Y_p(Ta j(h))=e\bigl(Y'_p(Sh)\bigr).
\]

The computation uses the two quotient representatives independently.
It needs neither a map between the quotients nor a choice of Haar measure
on the second vertex space.

The cited edition is `waldspurger-2009-twisted-weighted-fl`, SHA-256
`dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`.
