# Nonvanishing of the exceptional residue on compact-finite sections

This variant of `KPExceptionalResidueNonvanishingStatement` uses the submodule
`kpArchimedeanFiniteEisensteinSections` of `KPCoverBorelAutomorphy` throughout.
Write \(F\) for this intersection of smooth finite-level Eisenstein sections with the vectors
whose right translates by the preimage of the standard archimedean compact subgroup span
a finite-dimensional complex space. The ambient function types are unchanged.

`KPExceptionalResidueNonvanishingKFiniteProperties` uses the supplied rational lift. It takes the same
exceptional character, real exponent, root Hecke characters and completed L-functions as
`KPExceptionalResidueNonvanishingProperties`. The dominant chamber identity for flat families,
meromorphy on the common set \(U\) and the normalized limit `IsKPExceptionalResidue` for
\(\theta\) are all required only for inputs in \(F\). The assertion is conditional on such
continuation and residue data. `KPExceptionalResidueNonvanishingKFiniteStatement` specializes this property
to the Hilbert-symbol cover with its rational lift under the inverse-symbol defect and
torus injectivity hypotheses, for every injective coefficient character.

The assertion asks for some \(f\in F\) with \(\theta f\ne 0\) as a function on the adelic
cover. This is the nonvanishing needed for the nonzero map in the finite-place isotypy
assertion. It is motivated by the constant term of the exceptional residue and the
local images in Kazhdan and Patterson, *Metaplectic forms*, pp. 114 and 118. No scalar
formula for the constant term is part of the assertion.

`kpExceptionalResidueNonvanishing_of_kFinite` proves the implication to the smooth
nonvanishing statement. Given continuation data and a residue on the full section space,
restrict each of the three hypotheses to \(F\) by the first projection from the intersection.
The compact-finite witness then belongs to the full space and has the same nonzero image.
This argument needs no extension of a compact-finite continuation.
