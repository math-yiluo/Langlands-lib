# Height translations for standard Hecke operators

Let $B$ index $n+1$ nonzero complex numbers $a_j$, with real displacement vectors $Y_j$ in an $m$-dimensional Euclidean space. For $z\in\mathbb C^m$, `heightHeckeSpectrum` is the multiset of $a_j\exp(-z\cdot Y_j)$. The use of indices preserves multiplicities when some of the values coincide.

For a target spectrum $A$, write $c_i(A)$ for `standardHeckeScalar` at the local field $K$ with residue cardinality $q$. The function `heightHeckeProfile` sends $f$ to

$$
 x\longmapsto q^{i(n+1-i)/2} \sum_{|S|=i}\left(\prod_{j\in S}a_j\right)
 f\left(x-\sum_{j\in S}Y_j\right)-c_i(A)f(x).
$$

This formula also makes sense in a real normed space. Finite sums and translations preserve smoothness and compact support. Pulling back along a linear map $\Phi$ converts the formula with displacements $\Phi Y_j$ to the one with displacements $Y_j$ applied to $f\circ\Phi$.

The formula is derived from the Euler polynomial in `elementaryCoefficient` and the negative exponential convention of `compactHeightLaplace`. Expanding the product of the linear factors and extracting the coefficient gives the sum over subsets. In Euclidean space, `compactHeightLaplace_heightHeckeProfile` proves that for continuous compactly supported $f$ the transform is multiplied by the difference of the twisted and target scalars. Each weighted integrand has compact support and is continuous. Translation invariance of volume supplies the exponential of the sum of the displacements, which factors into the individual phases. This calculation allows arbitrary displacements and does not identify a particular local representation.
