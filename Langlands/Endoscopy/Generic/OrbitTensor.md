# Tensor products of measured orbital terms

The endoscopic side of the regular comparison in AGIKMS,
arXiv:2410.13504v3, Appendix D.3, pp. 183–184, can involve a product of
two groups. `OrbitTensorStatement` supplies the quotient normalization
for taking products of orbital rows in that comparison.

Take second countable locally compact Hausdorff groups $G,H$ with
bi-invariant Haar measures $μ,ν$. Let them act continuously on locally
compact totally disconnected Hausdorff spaces $Y,Z$ respectively, and
suppose the given product action is componentwise. For any orbital
terms $A,B$ on the two sides there exists an orbital term $T$ for
$μ × ν$ satisfying `TensorTerm A B T`.

The point of $T$ is the pair of points, its weight is the product of
weights and its unweighted integral distribution is the tensor product
of the two integral distributions. Also, `orbitVolume` measures the
inverse image of a set under the map $G_x g ↦ g^{-1}x$ on the left
stabilizer quotient, using the quotient measure of the term. For every
pair of sets $U ⊆ Y$ and $V ⊆ Z$, the volume for $T$ over $U × V$ is
the product of the two volumes over $U,V$ in the extended nonnegative
reals. This last equality applies directly to the sets defining regular
slices.
