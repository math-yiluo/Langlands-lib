# Relative convolution scales for paired tensors

Let $q:\prod_i G_i\to H$ be a proper surjective group homomorphism from a finite product. All groups are second countable locally compact Hausdorff topological groups with their Borel structures. Use Haar measures $\mu_i$ on the factors and $m$ on $H$, and put $\beta=\prod_i\mu_i$.

Assume two systems of scaled power families $f_i,g_i$ have local scales $a_i$ and $c_i a_i$ for the same $\mu_i$. Suppose the pointwise tensor of the $f_i$ is the pullback of $F$ on $H$ at every power index. `PairedTensorStatement` gives a scale $x$ for $F$ with measure $m$ and a scale $y$ for the tensor of the $g_i$ with measure $\beta$. For every measurable $U\subset H$ they satisfy

$$
m_{\mathbb R}(U) y=\beta_{\mathbb R}(q^{-1}U) \left(\prod_i c_i\right)x.
$$

The subscript denotes `Measure.real`, which assigns zero to an infinite measure value.

This internal identity refines the descent calculation in `KPArchScaledTensor`. The helper `tensor_of_map` takes the change of measure $m=d\,q_*\beta$ as given. Continuity descends along the quotient map. Compact support at index zero follows by taking the image of the product of local supports, and inversion symmetry follows factorwise. In the convolution step the integral becomes $d$ times a product integral, which separates into local convolutions. Induction gives scale $d\prod_i a_i$.

In `pairedTensor`, properness and surjectivity make $q_*\beta$ Haar, so Haar uniqueness supplies the positive $d$. Apply the helper also to the identity on the product with scalar one to obtain $y=\prod_i(c_i a_i)$. Evaluating the measure equality on $U$ gives the stated comparison by multiplication alone.
