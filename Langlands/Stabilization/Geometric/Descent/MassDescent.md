# Measured descent from a single class sum

The invariant rational sum in James Arthur, *A stable trace formula II.
Global descent*, (1.4), pp. 12–13, and the endoscopic sum in (2.8),
p. 25, use semisimple classes in the quotient. This module gives a
conditional reduction to one invariant coefficient and measured
unipotent inputs in a fixed solution of the coefficient recursion.

`MeasuredOrbit.MassData` requires an admissible orbital label, equality
of the masses of realized rows in each simultaneous rational class of
nonzero weight over its semisimple image, and a finitely supported class
mass function summing to the invariant elliptic coefficient at this label.
No finite support assumption is imposed at other labels. The class
function is zero at weight zero, with no constraint there on measured
rows. `SystemData.massData` derives these conditions from ambient
projection and the system inputs. At an elliptic label the projection
provides the factors on a finite set of classes. At a nonelliptic label
the invariant coefficient vanishes and any row of nonzero weight would
imply ellipticity.

For a bounded lift, `MassData.eq_value` normalizes the chosen measured
orbit, uses agreement to construct the complete rows in the chosen
distribution block, and evaluates the fibre sum. The descendant levels
and unipotent raw projection statements enter in the construction of the
rows. For a noncentral semisimple image, the dimension comparison and
the assumed equality on smaller unipotent cases identify this value with
the endoscopic inner sum in `eq_endoscopicValue`. Thus, given a measured
presentation on every fibre admitting a bounded lift, the fibre sums form
the unique selection normalized to zero on the remaining fibres.

`MassData.eventually_descent` uses the bounded representative theorem
for sufficiently large sets of places and the finite support regrouping
in `ClassMass.rationalSum`. For every selection from the system, the
weighted sum has finite support and equals the invariant elliptic
coefficient. Consequently the same sum gives the endoscopic coefficient
if and only if the two coefficients agree. The assumptions include
the three descendant and projection statements above and comparison on
smaller cases. This equivalence leaves the comparison for the ambient
group open.
