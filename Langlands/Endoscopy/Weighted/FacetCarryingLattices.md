# Lattice transport by a carrying element

In `Langlands.Endoscopy.Weighted.Facet`, let `C` be a chart and let
`g` carry the position `v` to `w` in the sense of
[`Chart.Carries`](FacetMotion.md).

* `Chart.Carries.smul_mem_lattice_iff`: if $g$ carries $v$ to $w$, then for every
  depth $d$, $gX$ lies in the lattice of the coordinates `f` at $(w,d)$ exactly when
  $X$ lies in the lattice at $(v,d)$. The lattice is described by geometric split
  bounds (`Chart.Coordinates.splitBound_iff`), the extension of $gX$ is the adjoint
  action on the extension of $X$ (`Chart.extend_smul`), and `Chart.Carries.bounds`
  compares the bounds.
* `Chart.Carries.smul_mem_strict_iff`: the same for the strict lattices. An element
  of a strict lattice lies in the lattice of some larger depth
  (`Chart.Coordinates.exists_lattice_of_mem_strict`), and a lattice of larger depth
  lies in the strict lattice (`Chart.Coordinates.lattice_add_le_strict`).
