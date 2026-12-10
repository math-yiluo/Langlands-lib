# Represented Harris CM levels at a geometric point

Let \(\Omega\) be an algebraically closed field with a map
\(p:\operatorname{Spec}\Omega\to\operatorname{Spec} F\).
`admissibleCMFieldBase` uses the relative dual existence and geometry
statements to admit the connected, locally Noetherian field spectrum.
`cmFieldPointClassTower` is the tower of normalized classes pointed at
the identity of that spectrum.

`representedCMFieldPointEquiv` identifies maps over \(\operatorname{Spec} F\)
from \(\operatorname{Spec}\Omega\) to a represented small level with the
pointed normalized classes at that level. Evaluating the representing
isomorphism gives the disconnected class presheaf at the field spectrum.
Evaluation on its connected component and then at its identity geometric
point gives the pointed classes. These two evaluations are isomorphisms
of level functors.

`representedCMFieldPointEquiv_map` follows from the level naturality of
representability and of the evaluations. For nested small levels with
relatively normal fine subgroup, `representedCMFieldPointEquiv_normalTranslate`
uses the original inverse transporter for the action of a representative
of the residual quotient.

The equivalence is a consequence of the normalized class presheaf and the
representing schemes in `HarrisTaylorCMSchemeLevels`, with the same level
transporter convention as `HarrisTaylorCMNormalActions`.
