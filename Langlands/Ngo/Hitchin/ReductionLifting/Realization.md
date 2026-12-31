# From a corrected transition to a lift

On the refined cover, the corrected cocycle still acts on the target frame after applying the group homomorphism. On the pullback of the refined cover to the reduction it acts on the original frame. Both facts follow from the two parts of `Problem.Fits` and the preliminary action identities.

Realize the corrected cocycle by a torsor with a frame. Descending the map of frames on the family gives the equivariant morphism to the target torsor. Descending on the reduction gives a morphism from the original torsor to the new total space, equivariant for the identity on the group. The composite agrees with the prescribed map on the reduced frame and hence everywhere by `Cover.frame_ext`.

`lift_total` combines this construction with the initial étale chart, the smooth lifts of frame and transition, and correction over the quasi-compact base. Its conclusion `Lifts` expresses all maps as maps of total spaces over the base, with separate projection and equivariance identities.
