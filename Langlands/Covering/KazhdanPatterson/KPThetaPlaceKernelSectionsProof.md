# Vanishing of the exceptional residue after a local kernel substitution

`kpThetaPlaceKernelSections` proves `KPThetaPlaceKernelSectionsStatement`,
the single-place vanishing for the tensor map in Kazhdan and Patterson,
[*Metaplectic forms*](https://www.numdam.org/item/PMIHES_1984__59__35_0/),
§II.2, p. 118, Theorem II.2.1.

The proof applies `kpThetaPlaceKernelSections_of_kFinite` to the global
kernel identity `kpExceptionalGlobalKernelKFinite`. The reduction constructs
the section with the substituted factor and its rational torus sum. In
positive rank it tests the residue of that sum against finite weights on the
compact group at infinity. Each average comes from an intertwiner into
compact-finite sections, where the global kernel identity transfers local
long-operator vanishing to residue vanishing. The weights separate continuous
functions on the compact group, giving vanishing for the original smooth
section. In rank zero the local kernel is trivial and the result follows
from homogeneity.
