# Global defect and affine rank for any unframed Picard model

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
111 (2010), §§4.8.2–4.9.3, pp. 68–70, relates the dimension of the stack
kernel to the affine rank of the connected Picard group. The following
criterion is a consequence of the comparison with a fixed unframed model
in `PicardAffineRankComparisonStatement` and uniqueness of the group
representing the sheaf of torsor classes.

Let $X$ be a scheme over an algebraically closed field $k$. Let
$j:J\to K$ be a homomorphism of commutative group schemes over $X$,
with $J$ smooth and affine over $X$. Fix unframed Picard representations
$P,Q$ for $J,K$ and a representation $R$ of the stack kernel of extension
along $j$. Assume `PicardKernelComparison X j P Q R`, including the
comparison after forgetting the trivialization and properness of the
identity component of $Q$.

`PicardAffineRankIffStatement` says that for each natural number $d$,
`HasGlobalDefect X j d` holds if and only if `HasPicardAffineRank X J d`
holds. The latter allows **any** unframed Picard model for $J$. Its
identity component must admit a Chevalley quotient with smooth connected
affine kernel of dimension $d$. In particular the converse must apply
when the given quotient belongs to a different model from $P$.

The criterion assumes the geometric comparison. In the cameral setting
one must still justify that comparison for the regular centralizer and
its Néron model in the range of §4.8.4. A framing at a marked point
requires its own dimension comparison.
