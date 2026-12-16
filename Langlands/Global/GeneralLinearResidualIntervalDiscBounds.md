# Uniform bounds on the auxiliary interval discs

Fix an interval chart $D$, real centre $x$ and direction $u$. For a strip $l\leq\Re\zeta\leq r$ and $|z|\leq R$, `discBaseSet` is the set of `perturbedLine` values with transverse variable zero and line argument $\Re\zeta$. It retains the full displacement $z$ along `blockDirection`. Compactness follows by mapping the product of a closed interval and a closed complex disc continuously into the space of block parameters.

For a unit direction and transverse vector $w$, put $v=\mathrm{unitLineCoordinates}(w,\Im\zeta)$. The parameter $s$ differs from its base value only by the imaginary displacement. In each block this difference is $i$ times one coordinate of the Euclidean expansion of $v$. The coordinate bound by the Euclidean norm implies `norm_perturbedLine_sub_le` in the supremum norm, and compactness gives

$$1+\lVert s\rVert \leq A(1+\lVert v\rVert).$$

The norm of `weylHeightTest` depends only on the real parts. For fixed height translations, `weylHeightTest_disc_bound` thus gives a bound uniform on the entire family of discs and over the finite permutation group. It uses continuity on the same compact base set and does not require the direction to be a unit vector.

Finally `alignedPoleProduct_bound` bounds the residual clearing product for any set $P$ of ordered interval pairs by $B(1+\lVert s\rVert)^{|P|}$ for all $s$. Each interval shift is a coordinate minus its fixed reference height, and `alignedPoleOrder_eq` gives exponent zero or one for each factor. These estimates are independent of any growth condition on the intertwining operators.
