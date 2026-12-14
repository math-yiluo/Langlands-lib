# Growth of a projected theta measure

`thetaBoxMeasure` restricts `puncturedThetaMeasure` on $E\times H$ to the second-coordinate condition $h\in U$ and projects to $E$. The subgroup $\Gamma$ is countable. When $U$ is measurable and evaluation of each lattice point is measurable in the parameter, `thetaBoxMeasure_apply` computes the mass of a measurable set $s$ by averaging the number of nonzero lattice points whose images belong to $s\times U$.

Suppose $U$ is stable under differences and almost all the transformations respect differences of lattice points. For a fixed such transformation, choose one point $\delta$ counted over $B(x,1)$ if any exist. Subtracting $\delta$ injects all remaining points into those counted over $B(0,2)$ by the triangle inequality and stability of $U$. The comparison of extended cardinalities works for infinite counts as well. Integration gives
$$\mu(B(x,1))\le \mu(B(0,2))+\nu(Y),$$
where $\mu$ is the projected measure and $\nu$ the averaging measure. For finite $\nu$ and finite mass on the ball of radius two at zero, `thetaBoxMeasure_hasTemperateGrowth` now follows from `hasTemperateGrowth_of_unitBall` on a finite-dimensional real normed space.
