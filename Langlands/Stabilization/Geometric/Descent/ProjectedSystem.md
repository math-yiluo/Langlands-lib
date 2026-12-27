# Invariant descent using projection over the semisimple class

This module derives a conditional form of the invariant formula (1.4) in Arthur, *A stable trace formula II*, §1, pp. 11–13, from the ordinary comparison and projection of *A stable trace formula I*, §2, pp. 27–30, (2.4)–(2.6), in the setting of a resolved coefficient system with `RawFamilies`.

`SystemSlice.ComparisonInputs` requires finiteness of local unipotent classes, orbital ratios on the resulting finite list of representatives for the distinguished component, and `OrdinaryDescent` for the ambient and descendant raw functions. The last hypothesis includes the comparison of ordinary measures and the raw coefficient identity. The slice itself supplies the descendant and its Jordan and distribution data in the same coefficient system.

`measuredOfProjection` assumes admissibility of the ambient label, ambient level and unramified character conditions, `DescendantLevelsStatement`, `UnipotentRawProjectionStatement` and `ProjectsOver` for the ambient raw function. It obtains hyperspecial descendant levels and chooses ratios constant on the component orbits. The finite list gives transportability. The comparison yields `RawComparison`, so `ProjectedTransport` gives preservation of the rows for every normalization. This derivation dispenses with a separate automorphism invariance hypothesis on the descendant raw function.

`MeasuredSystem.eventually_ofProjection` fixes the central extension and assumes the two statements about levels and unipotent projection. For all sufficiently large finite sets of places, it applies to every ambient case of the system and admissible label, subject to two further hypotheses.

* Central projection holds at the nonunipotent ordinary elliptic labels with the same semisimple part.
* Each bounded representative of a rational fibre admits a system slice with the comparison inputs above.

The raw source supplies projection at unipotent labels, since admissibility depends only on the semisimple part. `RationalFibre.eventually_boundedRep` supplies representatives on the support of the outer weight with a threshold uniform in the coefficient data. `ofProjection` equips those representatives with measured slices. Measured descent and invariance of the weight under the choice of outer representatives give finite support and the formula for `C.aEll e` for every such choice. The resulting measured system retains the ambient raw function and levels. The existence of the comparison inputs and the nonunipotent projection remain hypotheses.
