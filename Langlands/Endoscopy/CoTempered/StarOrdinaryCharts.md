# Ordinary presentations from individual linear factors

`StarOrdinaryChartsStatement` derives `StarFamilyAssembly.Linear` at a label ρ and length d ≥ 2. The hypothesis `Comparisons` concerns each attached supercuspidal realization. For each full block labeled (ρ,d), and each indicated interior block labeled (ρ,d − 2) when the interior is nonempty, it requires `Single` for the corresponding centered segment.

`Single` uses one head X and one map f from the group of the catalog block to the general linear group of that head. A vector space equivalence intertwines the single factor action with the action of X along f. Each one-factor presentation of a pair is compared with a table Levi by inner conjugation preserving the half character and the residual projection. The linear group coordinate must agree with f on the unique factor after transport by `identify`. For the full block with target in the family and multiplicity two, the same coordinate must also satisfy `StarOrdinaryProjection.Face` for an endpoint Levi. There is no face requirement for the interior block.

The conclusion compares the tensor action of each presentation with every head realizing the given segment and supplies the endpoint comparison where required. The hypotheses retain the geometric comparisons and the identification of the catalog representation with one head.

This reduction combines the single-factor evaluation used in `OneBlock` with uniqueness of segment heads and the ordinary face calculation. It serves the paired deletion in AGIKMS, §7.5, pp. 131–132, and Appendix C, Theorem C.4.4(1), pp. 175–176.
