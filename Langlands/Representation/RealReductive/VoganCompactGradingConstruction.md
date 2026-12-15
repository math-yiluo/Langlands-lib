# Theta-stable parabolics from compact gradings

`RealReductiveGroup.thetaParabolicOfGrading` constructs the data of `VoganThetaParabolic` for an inner type group and an element $Z$ of its real compact Lie algebra. It assumes that the eigenspaces of $\operatorname{ad}(iZ)$ for real eigenvalues span the complex Lie algebra. This internal construction isolates the passage from a grading to the parabolic used in refined induction.

Take the subalgebra of nonnegative degrees. The Cartan involution fixes $iZ$ and thus preserves this subalgebra. By `compactGrading_normalizer_eq` its real normalizer equals the centralizer of $Z$, so we can give the normalizer the real reductive subgroup structure of that centralizer. The complexified Lie inclusion is injective by flatness, and the compact centralizer theorem identifies its range with the kernel of $\operatorname{ad}(iZ)$.

The projection of `RealGrading.leviProjection` along positive degrees now gives a Lie retraction. The normalizer fixes $iZ$, so equivariance follows from the equivariance of the inclusion and uniqueness of the projection along the positive ideal. The lemmas `thetaParabolicOfGrading_levi` and `thetaParabolicOfGrading_nilradical` identify the ambient Levi algebra and nilradical with the zero and strictly positive parts respectively.
