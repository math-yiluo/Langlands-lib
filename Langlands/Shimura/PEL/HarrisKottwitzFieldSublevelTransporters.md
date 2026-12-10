# Transporters on framed sublevels over a geometric field

A morphism of Harris levels induces a transporter on the Weil-compatible frame orbits. The field lift of a frame is formed by base-changing the abelian data along the geometric field test and taking the finer-level orbit of the pulled-back frame.

`cmFieldFramedSublevelLift_map` identifies the image of this lift under a level morphism with the lift formed after acting on the original frame by the transporter's element. The abelian datum is the same on both sides. The equality of orbits follows from equivariance of the frame base-change equivalence for the right similitude action.

`representedCMFieldFramedSublevelMap` realizes the framed lift as a morphism from the geometric field test to the finer-level scheme. `representedCMFramedSublevelMap_comp_transporter` describes composition of this morphism with a level map. Under the pointed representability equivalence, the composition corresponds to the numerical class of the transported representative. Congruence of numerical classes then gives the equality even when the proofs of the positivity and numerical conditions are supplied separately.

These are consequences of the frame base-change and pointed representability formulas for the Harris level tower.
