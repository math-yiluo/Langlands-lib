# Rectangular blocks over the infinite adeles

For a number field $K$, `kpInfiniteRectangularCoordinates` regroups a rectangular matrix over $K_\infty$ as a tuple of matrices over the completions $K_v$. This is a continuous additive equivalence, with inverse given entry by entry. It supplies coordinates for computing the Haar factor of the action of two diagonal blocks on one upper block.

For $g\in\mathrm{GL}_a(K_\infty)$ and $h\in\mathrm{GL}_b(K_\infty)$, `kpInfiniteRectangular_map` proves that the map $X\mapsto gXh$ sends any additive Haar measure $\mu$ on the $a$ by $b$ matrix space to
$$
\left(|\det g|_\infty^b |\det h|_\infty^a\right)^{-1}\mu.
$$
Here $|x|_\infty=\prod_{v\mid\infty}\|x_v\|^{m_v}$, with $m_v=1$ for real places and $m_v=2$ for complex places.

The calculation derives from `infiniteCompletion_map_mul_left` and `haarMeasure_map_rectangular`. The first gives the scalar Haar formula for the character $x\mapsto\|x\|^{m_v}$. The second applies this formula to matrices at each place. Evaluation at a place preserves matrix multiplication and determinants, and sends unit determinants to units. Hence the coordinate action is the product of the local actions. Mapping the product measure and multiplying the local factors with `pi_nnreal_smul` gives the formula for one Haar measure transported through the inverse coordinates. Uniqueness up to scalar gives the result for $\mu$.
