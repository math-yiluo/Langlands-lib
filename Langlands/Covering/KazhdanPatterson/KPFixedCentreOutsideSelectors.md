# Outside Hecke words detecting the prescribed lift

`KPTraceCoverData.IsTameWordOperator` specifies a family of transformations of local functions indexed by words in the standard generators and their adjoints. It requires the actual `tameWordFactor` for a tame place, a uniformizer giving standard generators, and a Haar measure on the twisted extension.

`SelectsLift` requires the transformations applied to any left level-invariant function to give a sector selector for the local lift to the specified cuspidal component, at the specified eigenvalues. This is uniform over finite right-invariant quotient measures. The equivalence between the local lift and the parameter equality in `IsKPSectorSelector` is required on discrete genuine summands with the specified centre and lifted support.

`operator_of_target` equips the twisted extension with the topology from the tame splitting and takes a Haar measure. The spherical target for this measure gives the selector by `tameSelector`. Then `HasTameTargetsOutside.selectors` uses choice to make these selections simultaneously outside the finite set, at the eigenvalues `kpLinearParameters` of the linear class. The choices can be made before fixing the base factors or the quotient measure.
