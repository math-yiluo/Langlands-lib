# Condition (c) at a place of the simultaneous family

`CriticalKernelStatement` specializes the kernel test of the standard-degree family to the map used in a critical place expansion. It applies to any lift \(p\) of the given standard seed with finite centralizer centre, under `TablePlace.CriticalDegree`. The simultaneous place enumeration uses the finite place \(u_0\) of the globalization.

There is a unique equivalence \(\tau\) between the archimedean indices of the family and the infinite places of the base field that agrees with the place enumeration. For this equivalence there is an index \(j\) over the testing set. At \(j\), and in the unitary series at every index over this set, both of the following hold.

* The specialization to the local \(R\)-group satisfies `RDiagram.KernelTest`.
* For any `CriticalPlace` at that index with the stated `KernelCoordinates`, the composite through the packet \(R\)-group satisfies `CriticalPlace.KernelCondition` for the given determinant map.

The coordinate hypothesis includes a global component map and a homomorphism from the packet \(R\)-group into the tested local \(R\)-group making the square commute. It also asks for coordinates on the global torus indexed by doubled blocks, with finite fibres. A reflected block must invert its coordinate. The conclusion does not construct the packet, these coordinates or the commuting square.

## Mathematical origin

This compares the finite fixed-point definition of regularity in `RDiagram` with the signed action on the real coordinates of the doubled planes in `CriticalPlace`. The place quantifiers come from the following hypotheses and their use in the critical comparison.

* J. Arthur, *The Endoscopic Classification of Representations*, Assumption 5.4.1(c), p. 285 and §6.4, pp. 330–332, `arthur-2013-endoscopic-classification`, SHA-256 `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.
* C. P. Mok, *Endoscopic classification of representations of quasi-split unitary groups*, v5, Assumption 6.4.1(c), p. 178 and §7.4, pp. 201–204, `mok-1206-0882-v5`, SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`.
