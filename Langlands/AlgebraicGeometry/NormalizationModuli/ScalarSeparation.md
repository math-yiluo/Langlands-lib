# Detecting the discriminant bound on a fibrewise dense open

`SeparatingScalars P` for a collection $P$ of elements of a commutative ring $R$ means that elements of $R$ are equal if they agree after localization at each $r$ in $P$. The definition uses the equivalent condition of equality after multiplying by some power of each $r$.

## Geometry

For a smooth family $X\to S$ and an open $W$ containing a same-fibre generization of each point, `separatingScalars_of_dense` proves this condition on any affine open $V$ of $X$ for the scalars with principal opens contained in $W$. Indeed $V\cap W\to V$ is schematically dominant by `FibreGenerizationDense.schematicallyDominant` applied to the smooth family restricted to $V$. The kernel formula for affine targets gives injectivity on global sections even without quasi-compactness of the immersion. Germs of two sections at points of $V\cap W$ agree because a suitable principal open contains the point and its defining scalar becomes a unit there. This gives equality on $V\cap W$, hence on $V$.

## Algebra

The equality test extends to finite projective modules by exhibiting them as retracts of finite free modules. In `SeparatingScalars.discr_bound` let $B$ be a finite free $R$-algebra with basis discriminant $d$, let $C$ be finite projective over $R$, and suppose $f:B\to C$ satisfies the following conditions at each $r$ in a separating collection.

* Two elements with the same image become equal after multiplication by some power of $r$.
* Each element of $C$ maps into the image of $f$ upon multiplication by some power of $r$.

Then $f$ is injective and $dC$ is contained in the image. The first claim follows from the equality test on $B$. For the second, take a common exponent for a finite generating family of $C$ at each $r$. The resulting power sends all of $C$ into the image. Thus a pair of elements agreeing after multiplication by every scalar taking $C$ into the image must agree by the equality test on $C$. This is the separation hypothesis of `discr_mul_mem_range` from `TraceBound`, which supplies the bound.
