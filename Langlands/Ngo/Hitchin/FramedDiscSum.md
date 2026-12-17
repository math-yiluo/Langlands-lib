# A sum of local defects on a framed curve

`framed_disc_sum` applies to a finite cover of a Noetherian scheme of
dimension at most one, with a normalization and lifted Weyl and deck
actions. It uses a finite collection of generically regular toral arcs
with Weyl-equivariant maps to the cover. The maps followed by inverse deck
translations must present the base changes of the cover to the corresponding
completed local spectra. Their centres must be distinct closed points and
must contain the support of the direct image of the normalization quotient.
The conclusion identifies the equivariant normalization defect with the
sum of the Lie defect dimensions of the arcs.

`lift_completed_cameral` applies `Defect.normalization_completed` at the
identity deck coordinate. The isomorphism in
`Local.cameralSchemeNormalization_iso` identifies this pullback with the
spectrum of the normalized cameral algebra. A Weyl element acts on the
pullback by the two given actions, and the isomorphism intertwines this
lift with the normalized Weyl action. This supplies the required maps on
normalizations.

Each translated square on normalizations is Cartesian by pasting with the
two deck isomorphisms. The direct image of the quotient has finite closed
support and finite-length stalks. `Defect.completed_pull` identifies the
stalk at each centre with the completed quotient sections, and
`Local.cameralSectionsEquiv` identifies these with the algebra quotient.
Composing the product of these equivalences with `Defect.germPi_bijective`
gives the desired bijection. `Defect.pull_comp` shows it is exactly
`framedCameralRestriction`. Finally `Local.lieDefectIndex` gives finiteness
of each local Lie defect and `framedCameralRestriction_sum` computes the
invariant dimension, with one term for each arc.
