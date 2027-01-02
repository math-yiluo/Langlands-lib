# Chamber inequalities in even orthogonal groups

`Langlands.Endoscopy.GenericIntertwining.EvenChamberConesStatement` concerns the quasi-split even orthogonal models over a p-adic field. Choose a splitting field of characteristic zero with a specified square root of the discriminant parameter and a standard flag `s`. In the split basis, a cocharacter belongs to the matrix cone of a parabolic if every nonzero entry of every element has row exponent at least its column exponent.

For the special orthogonal group the cones of parabolics with the standard Levi of `s` cover the integral split center. Within that center a cone consists precisely of the directions on which every restricted weight of the dual nilradical is nonnegative.

For the full orthogonal group assume `Even.FullParabolicStatement` and suppose that `s` has no wing or its last cut is `m`. These are the flags for which the standard Levi contains the reflection interchanging the last pair of split coordinates. The cones cover exactly the part of the integral split center on which the last coordinate is zero. Within that part the same nilradical inequalities describe each cone. The last condition matters when the binary residual plane splits. The statement makes no assertion about the full group for other flags.

This is a geometric input derived for the common-face argument in the study of adjacent regularity for AGIKMS v3, Proposition 1.7.2 and §A.6. It includes weak inequalities so that shared boundary directions are retained.
