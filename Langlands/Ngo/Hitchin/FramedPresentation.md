# Translated Cartesian presentations of a toral disc

`FramedFibre.presentation` compares a formal disc with a cover in the
coordinates of `FramedFibre.Coordinates`. An `IsCameralDisc` presentation
provides a frame on the disc and a Cartesian model of the toral cover with
Weyl action. Together the frame and the map to the base-changed curve give
a map to the splitting cover. The Cartesian coordinate square then lifts
the local cameral scheme to the geometric fibre. Cancellation of that
square proves the new square Cartesian.

The Weyl equivariance of the lift follows by checking both coordinates.
The toral coordinate uses the action in the disc presentation, and the
frame coordinate uses that the local Weyl action fixes the coefficient
ring. Pasting with the square of each inverse deck automorphism gives the
remaining Cartesian squares. These comparisons allow the same local
algebra to be used for all frames over one disc in `framed_disc_sum`.
