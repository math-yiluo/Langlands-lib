# A local Picard kernel over the ground field

In the last comparison of Ngô, *Le lemme fondamental pour les algèbres
de Lie*, §3.11, pp. 54–55, the residue field \(K\) can be a finite
extension of the ground field \(k\). Given a morphism of smooth
commutative affine groups on the \(K\)-disc and a `PicardKernelModel`
over \(K\), `residueKernel` takes Weil restriction of this model to
\(k\). The result is an affine commutative group of finite type.

For each \(k\)-algebra \(A\), `residueIncl` uses the identification
of its points with points of the model over \(K\otimes_k A\), then
the kernel inclusion. This natural homomorphism is injective and has
image the kernel of the Picard map evaluated at \(K\otimes_k A\).

For \(K/k\) separable, `residueKernelIso` gives the product of the
base changes of the model along all embeddings into an algebraically
closed extension of \(k\). `residueKernel_dim` uses field extension
invariance and `AffineWeil.dim_groupScheme` to obtain dimension
\([K:k]r\) from dimension \(r\) of any one factor. This calculation
assumes a model over the residue field and a dimension for one factor.
In the endoscopic application \(r\) is the local resultant order.
