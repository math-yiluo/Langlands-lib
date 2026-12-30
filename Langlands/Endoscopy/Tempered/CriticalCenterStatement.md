# Finite centre from the critical multiplicities

`CriticalCenterStatement` concerns the full matrix centralizer of a parameter
image with the multiplicity data of a `CriticalRow`. Assume the local packet
table presents the parameter. In the regular case `CriticalRow.Blocks` gives
the multiplicity matrices of `PlaneBlocks`. In each exceptional case it gives
the determinant description and a `RankOneCover` of the identity component.

The centre of this centralizer is finite. In the exceptional cases every
barred realization also has a `RankOneBlock` whose map is the given cover
followed by projection. Its exponent is two exactly when the central sign
maps to a fixed central element.

`CriticalRow.Realization.ofBlocks` uses this statement at the image of the
homomorphism into the chosen simple datum. The global lift over the seed,
the identification of its centralizer, reductivity, adjoint and root number
data and the place and Hecke hypotheses are still required. The constructor
supplies the finite centre field of `CriticalRow.Realization`.

This is a derived criterion for the finite centre test in the restricted
comparison. The critical multiplicity patterns and the corresponding
archimedean test come from the following sources.

* J. Arthur, *The Endoscopic Classification of Representations*, Assumption
  5.4.1(c) p. 285 and §6.4 pp. 330–332, `arthur-2013-endoscopic-classification`,
  SHA-256 `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.
* C. P. Mok, *Endoscopic classification of representations of quasi-split
  unitary groups*, v5, Assumption 6.4.1(c) p. 178 and §7.4 pp. 201–204,
  `mok-1206-0882-v5`, SHA-256
  `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`.
