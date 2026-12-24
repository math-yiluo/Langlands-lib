# Principal chamber descent from rational matching

`PrincipalData.RationalRays` describes translated Levi tests for every
reflection-stable cut. The levels have compact preimages and the scalar
for each Weyl label is fixed before the translation depth varies. At all
sufficiently large depths the supports satisfy the strict level and root
conditions in `Descent.OnRay`. The ambient images of the Levi sets must
come from `PinnedChambers`, and each pair of Levi sets must have the
measured motion and root and pairing data of `CentralRay`. Both conditions
refer to the same rational models throughout.

`PrincipalData.chambers_of_norm` derives `ChambersOver F` for the saturated
rational rows. It uses the rational reductive realization of the ordinary
ambient group and of each standard ordinary Levi, together with the
matrix realizations on the twisted side, for the Haar conditions.
For each sufficiently large depth it keeps the same levels, chambers
and scalars. `PinnedChambers.incidence` gives incidence simultaneously
on the saturated rows. `CentralRay.deforms` produces the central
deformations for each relevant Weyl label. These applications use the
norm row, norm incidence, factor line and norm family statements as
hypotheses. The field for the central maps is the base of the norm datum,
which may differ from the field of the matrices.
