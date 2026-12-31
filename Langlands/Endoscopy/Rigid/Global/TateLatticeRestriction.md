# Applying lattice duality to a restricted two-cocycle

`Expression` records a local identity in the ambient coefficient group. To prove it, `resolve` identifies the decomposition group with a group $H$ acting on a module $M$ with a Tate class. Restrict the original two-cocycle and project it to $M$, equipping the lattice with the action pulled back to $H$. Apply `forms` there and map the resulting equality back. The composite on coefficients need only agree with the desired projection on the entries of the restricted cocycle. The image of the Tate representative may differ from the desired factor set by a differential. Multiply its primitive by the invariant linear form and add the result to the cochain from `forms`.

`retract_boundary` supplies this auxiliary primitive in the case where the target of a retraction has vanishing second cohomology. Apply the retraction to the cocycle and use the characterization of zero under the projection from cocycles to cohomology.
