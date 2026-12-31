# Comparing the lifted cocharacters with the source frame

`SourcePlacement.FrameLift` gives two tests for the torus condition in `SourcePlacement.LeviTorus`. Both tests use one geometric point `v` of the connected centralizer of the source and the given frame conjugator. The common target is the pinned cocharacter of the original group prescribed by the orbit coordinates.

* For a cocharacter in the barred coroot lattice, take its image under `g` in the ambient lattice, read it in the actual ambient torus of the full transfer using `read.data.a.l`, and include it in the ambient group. Apply conjugation by the image of `v` and then the frame conjugator.
* For a central cocharacter, transport it to the lower Levi by `shift.D.inner`, then use the lower pinning, the embedding of the Levi in the centralizer and conjugation by `v`. Include the result in the ambient group and apply the frame conjugator.

Each test requires equality with the common target on the indicated lattice. The construction `FrameLift.leviTorus` assumes these tests and the root norm hypothesis. It does not assert the existence of the point `v` with these properties.

The proof replaces `v` by its product with the image of the inverse of `lowerConjugator` from `ShiftedPinnedLift`. On central cocharacters this correction is invisible by `DiagramShiftData.central` and `DiagramLieCoverTorus.isCentral_cocharacter`. On the coroot lattice the correction gives the ambient lift by `AmbientCoordinates.lower_lift` and the inclusion square of the Levi. The frame torus has the required cocharacters by `barredIso_coord`, `lowerIso_coord` and the square for the inclusion in the source centralizer. `torus_ext_of_central_coroot` gives equality of the full torus maps to the ambient group. Finally the conjugated inclusion of the centralizer is a monomorphism, so this comparison holds already inside the centralizer.
