# Finite exceptional factorization from smooth intertwining continuation

`kpThetaFiniteFactorizationFromSmoothSections` proves
`KPThetaFiniteFactorizationStatement` from `KPExceptionalGlobalKernelStatement` and
`KPCoverSmoothSectionsStatement`. The factorization is the finite part of the
description of the exceptional representation. [Kazhdan and Patterson, *Metaplectic forms*, §II.2, Theorem II.2.1, p. 118](https://www.numdam.org/item/PMIHES_1984__59__35_0/)

The proof extracts the meromorphic continuation clause for the longest intertwining
integral from `KPCoverSmoothSectionsStatement` and applies
`kpLongIntertwiningContinuationProperties_of_meromorphicContinuation` to glue it to the
integral on the whole dominant chamber. On the intersection of its holomorphy domain
with that of the Eisenstein series, the kernel comparison transfers local factorization
and nonvanishing of the normalized longest residue to the Eisenstein residue.

Single-place isotypy follows from `kpThetaFiniteComponentProperties_of_residueInputs`.
The local image properties and this isotypy give the finite restricted tensor
factorization via `kpThetaFiniteFactorizationProperties_of_local`.
