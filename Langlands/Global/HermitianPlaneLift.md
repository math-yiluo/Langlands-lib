# Lifting plane vectors on a summand

`HasPlanePivot e I` says that $y$ is invertible with $y^{-1}-1$ in $I$
whenever $y-1$ lies in $I$ and is fixed by the scalar $e$.
`IsFrameFiltrationAt.planePivot` obtains this condition from the inverse
correction in a separated compact filtration.

For the congruence subgroup in `HermitianPlaneCongruence`, let $I=nO$.
The set `IsPlaneCongruenceLevel.orbit` consists of the images of
$v_b=(0,1,-\sigma b)$. Assume the diagonal entries are symmetric and
$b$ belongs to $O$. Given the pivot condition, `mem_orbit_iff` says
that $v$ is in this orbit exactly when

* $v-v_b$ belongs to the coordinate grid for $I$,
* the Hermitian value of $v$ equals $-(b+\sigma b)$, and
* $(1-e)v=(1-e)w$ for some $w$ in the orbit.

For an idempotent $e$, the last condition tests the complementary
summand. This is the lifting argument of `HermitianFrameAxisOrbit`
adapted to a diagonal block of arbitrary finite size. Write $w=g v_b$
and apply $g^{-1}$ to $v$. The resulting displacement from $v_b$ still
lies in the grid and is fixed by $e$. The pivot condition applies to the
first hyperbolic coordinate. `lift` uses the shear and scaling formulas
of `HermitianPlaneOrbit` to reach this vector. Both transformations and
their inverses satisfy the grid bounds and have zero selected block.
Multiplying on the left by $g$ gives the desired representative.
