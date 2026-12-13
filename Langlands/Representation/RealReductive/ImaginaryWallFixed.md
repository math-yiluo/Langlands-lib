# The derived algebra at an imaginary wall

`ImaginaryWall` collects a normalized root plane, a Cartan and an element of its subgroup on the single wall for the root pair. These are the Lie theoretic data used by `RankOneCentralizerMeasureStatement`.

The proof of `fixed_mem` adapts the weight basis argument of `RealCartanRankOneFixed` to imaginary roots. A nonzero coefficient of a fixed vector must belong to a weight on which the element acts by one. The zero weight contributes a real Cartan vector. On the two singular root lines use `rootPlane_mem_cartanRootSpace` with the vectors $U+iV$ and $U-iV$. Real parts of all their complex multiples lie in the plane.

A Cartan vector in the kernel of the root thus commutes with the fixed Lie algebra. Near the identity, the logarithm of a group element commuting with the wall element is fixed, by equivariance and local injectivity of the exponential. The subgroup fixing the kernel vector is therefore open in the centralizer. It contains the identity component, proving `adjoint_kernel`.

In coordinates $j(x,z)=xT+\operatorname{Re}(z)V+\operatorname{Im}(z)U$, the invariant trace pairing has diagonal $(-c,c,c)$ by the three bracket relations, with $c=B(U,U)>0$ by positivity of the involution. This proves injectivity. Brackets of fixed vectors lie in the image, and each coordinate vector is such a bracket up to sign. Thus conjugation preserves the image. A linear left inverse gives its continuous action `act` in coordinates, preserving $x^2-|z|^2$ by trace invariance. Since the kernel is fixed, fixing the axial or real plane vector is equivalent to fixing the corresponding Cartan pointwise.
