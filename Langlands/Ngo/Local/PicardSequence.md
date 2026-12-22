# Picard sequences modulo the component lattice

Let the split pinned group be in good characteristic, and let the disc over an
algebraically closed extension $K$ carry a generically regular semisimple
parameter. Write $P$ for the local Picard functor and endow $P(K)$ with the
geometric topology from any ind-scheme presentation.

`PicardSequenceStatement` asserts that if for every $i$ some positive power of
$x_i\in P(K)$ belongs to the component of $1$, all the $x_i$ arise by evaluating
a single element of $P(\prod_{i\in\mathbb N} K)$. There is no uniformity
requirement on the powers. Consequently, given a group homomorphism $l$ lifting
the component quotient modulo torsion as in `SpringerComparison.IsComponentLift`,
every sequence $x_i$ can be written as $l(j_i) z_i$ for the coordinates $z_i$
of one element of this product-ring group.

The assertion is an auxiliary step toward the boundedness modulo a lattice in
Ngô §3.4. It uses the discrete valuation quotient and affine kernel from the
comparison with the normalized cameral model. It describes interpolation on
the Picard side and makes no assertion about the existence of a lattice lift.
