# Orbital measures of a semiregular connected centralizer

`rankOneCentralizerMeasure` proves `RankOneCentralizerMeasureStatement` by comparing the two quotient measures separately in a common three-dimensional space. The embedding into the ambient algebra is

$$
j(x,z)=xT+\operatorname{Re}(z)V+\operatorname{Im}(z)U.
$$

The hypothesis on positive roots rules out all singular roots except $\pm\alpha$, since passing to the opposite root inverts the character. This gives the wall data of `ImaginaryWallFixed`. That module proves injectivity of $j$, the induced linear action of the connected centralizer $L$ preserving $x^2-|z|^2$, and the pointwise invariance of $\ker\alpha$. It also identifies the stabilizers of $(1,0)$ and $(0,1)$ with the intersections of $L$ with the original and Cayley Cartan subgroups, respectively. `ImaginaryWallOrbits` identifies the two orbits with the positive elliptic sheet and the split unit orbit.

The group $L$ is closed because the centralizer is closed and the identity component is closed in it. Thus $L$ inherits local compactness and second countability from the zero group. Connectedness of the real points gives commutativity of each Cartan subgroup by `commute_of_mem_cartanSubgroup`. The unit orbits are closed with nonzero fiber mass by `rankOneUnitMass`. We can therefore apply `rankOneOrbitComparison` for each axis $p$, obtaining a positive constant depending on the quotient measure and the axis.

For $Z\in\ker\alpha$, use the continuous test $v\mapsto F(Z+j(tv))$ on the unit orbit. Equivariance of $j$ and invariance of $Z$ identify the quotient integral with the descent integral at $Z+t j(p)$. The inverse in the orbit map agrees with the inverse in `cartanDescentIntegral`. By `rankOneOrbitScaling`, the fiber integral is the normalized orbital integral of $v\mapsto F(Z+j(v))$ at $(t,0)$ or $(0,|t|)$, including negative $t$.

Finally $Z=Y-\operatorname{Im}(\alpha(Y))T$ belongs to the kernel by the imaginary-root identity and the normalization of $T$. Its ambient value agrees with that of $\kappa Y$, and $V'$ has the same ambient value as $V$. This gives the two asserted identities with the same test and embedding. Both constants are nonzero real scalars viewed in $\mathbb C$. The calculation uses continuity alone for the change of variables, so the compact support hypothesis needs no additional argument.
