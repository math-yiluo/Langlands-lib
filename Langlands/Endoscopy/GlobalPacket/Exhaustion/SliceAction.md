# A single test action on the restricted Hilbert product

For a tuple $a$ of indices of `AdmissibleFactors`, `Pullback` records joint
continuity of each adelic coordinate action, local uniformity of the places
where the chosen unit vectors may move, and fixation by the prescribed
units off a finite set. `factors` forms `UnitaryFactors` on the original
local Hilbert spaces by composing the local representations with the place
projections.

`Realizes` says that a test action is the action obtained from a Hilbert
restricted product of precisely these factors. It includes the continuous
operator families and common finite-dimensional image on each parameter
space. The product and the action on the entire symmetric Hecke module are
chosen once for the tuple.

`SliceActionStatement` gives such an action whenever the tuple belongs to
the prescribed local unramified subsets outside a finite set. It assumes
the ordinary Hecke setting, coverage of compact sets by outside levels,
normalized Haar factors, a `SliceFamily`, and the per-space `OnSlice`
conclusions of `SliceOperatorsStatement`. It uses the restricted product,
normalization and integration results named in its premises.

This is an internal realization step for the restricted Hecke modules in
Arthur, *The Endoscopic Classification of Representations*, §1.5, pp. 45–46,
and Mok, arXiv:1206.0882v5, §2.5, pp. 34–35. Identification of the resulting
representations with automorphic summands requires the spectral comparison.
