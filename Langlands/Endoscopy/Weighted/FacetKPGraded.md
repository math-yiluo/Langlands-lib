# Lattices, strict lattices and graded actions at a Kaletha–Prasad point

This module derives formal consequences of a point
`p : C.KPPoint Bd hP v` (defined in `Langlands.Endoscopy.Weighted.FacetKP`).
Such a point consists of an apartment point `p.x` and a rational point `p.g`
such that, writing `y = p.g • apartmentMap p.x`,

- for every rational depth `d`, the extension of `X` lies in `C.splitBound v d`
  exactly when `Ad(g⁻¹) X ∈ 𝔤_{x,d}`, where `𝔤_{x,r}` is
  `(kpLieFiltration Bd hP).lieFiltrationReal p.x r`, the real-depth Moy–Prasad
  lattice of the Library's constructed `LieFiltrationData` (Kaletha–Prasad
  §13.3.1, §13.3.3);
- the full fixer `C.Fixes v` is the bounded stabilizer
  `Bd.base.compactStabilizer y`, that is `G(F)^1 ∩ Stab(y)`
  (Kaletha–Prasad Definition 4.1.26 and Theorem 4.2.15).

Nothing here proves that a `KPPoint` exists; that is `FacetKPPointStatement`.
The graded pieces `𝔤_{x,r}/𝔤_{x,r+}` and the action of the stabilizer on them
are the objects of Moy–Prasad theory (Kaletha–Prasad §13.3); the results below
transport them to the chart's coordinate lattices.

## Periodicity

`kpLieFiltration_isPeriodic` states that the constructed lattices are periodic
(`𝔤_{x,r+1} = 𝔪 𝔤_{x,r}`). It is the second component of
`moyPrasadLiePeriodic`, applied to the proved models `moyPrasadModel`,
`centralizerModel`, `affineRootGroupModel`, `minimalCongruentOrder` and
`minimalCongruentCentralizerOrder F G Bd.base`. Periodicity is the hypothesis
under which the Library describes the strict lattices: by
`mem_lieFiltrationPlusReal`, `X ∈ 𝔤_{x,r+}` exactly when `X ∈ 𝔤_{x,s}` for some
`s > r`, and `lieFiltrationReal_antitone` makes the real-depth lattices
decreasing.

## Lattices and the fixer

- `Chart.KPPoint.fixer_eq`: `C.fixer v` equals
  `Bd.base.compactStabilizer y` as subgroups; this is the fixer field of `p`.
- `Chart.KPPoint.mem_lattice_iff`: for coordinates `f : C.Coordinates`,
  `X ∈ f.lattice v d` exactly when `Ad(g⁻¹) X ∈ 𝔤_{x,d}`. The proof rewrites
  `f.lattice v d` by `Coordinates.splitBound_iff` and applies the lattice field
  of `p`.
- `Chart.KPPoint.mem_strict_iff`: `X ∈ f.strict v d` exactly when
  `Ad(g⁻¹) X ∈ 𝔤_{x,d+}`. By `mem_lieFiltrationPlusReal` the right side means
  `Ad(g⁻¹) X ∈ 𝔤_{x,s}` for some real `s > d`. If `X ∈ f.strict v d`, then
  `Coordinates.exists_lattice_of_mem_strict` gives a rational `δ > 0` with
  `X ∈ f.lattice v (d + δ)`, and `mem_lattice_iff` gives the right side with
  `s = d + δ`. Conversely, choose a rational `q` with `d < q < s`; antitonicity
  gives `Ad(g⁻¹) X ∈ 𝔤_{x,q}`, hence `X ∈ f.lattice v q`, and
  `Coordinates.lattice_add_le_strict` places `X` in `f.strict v d`.
- `Chart.KPPoint.conj_mem_filtrationStabilizer`: assuming
  `(kpLieFiltration Bd hP).IsAdjointCompatible` (the descent of the lattices to
  the reduced building), for `h` in the full fixer the conjugate `g⁻¹ h g` lies
  in `filtrationStabilizer p.x`, the group of rational points `c` such that
  `Ad(c)` and `Ad(c⁻¹)` preserve every `𝔤_{x,r}` with `r ≥ 0`. Indeed `h`
  fixes `y`, so `g⁻¹ h g` and its inverse fix `apartmentMap p.x`; by
  `lieFiltrationOnBuilding_apartmentMap` and
  `map_adjoint_lieFiltrationOnBuilding` an element fixing `apartmentMap p.x`
  maps each real-depth lattice `𝔤_{x,r}` onto itself, and
  `lieFiltrationReal_coe` identifies the nonnegative-depth lattices with those
  of `filtrationStabilizer`.

## Graded pieces

Fix coordinates `f`. The additive map

`Chart.KPPoint.toGraded f d : f.lattice v d →+ gradedLie p.x d`,
`X ↦ Ad(g⁻¹) X mod 𝔤_{x,d+}`,

is well defined by `mem_lattice_iff` (`toGraded_apply` records its value). It
is surjective (`toGraded_surjective`): a class represented by `Y ∈ 𝔤_{x,d}` is
the image of `X = Ad(g) Y`, by `genericAdjoint_inv_apply`. Its kernel is the
strict lattice `f.strict v d`, viewed inside `f.lattice v d`
(`toGraded_ker`), by `mem_strict_iff`.

Let `t : Transport R k` be a transport whose common grades are the images of
the leading-term maps of `f`, `hr : ∀ d, (f.leading v d).range = t.grade v d`.
Then `Coordinates.quotient` identifies `t.grade v d` with the quotient of
`f.lattice v d` by `f.strict v d`, and the first isomorphism theorem for
`toGraded` gives

`Chart.KPPoint.gradeEquiv f hr d : t.grade v d ≃+ gradedLie p.x d`,

the composite of the inverse of `f.quotient v d t (hr d)`,
`QuotientAddGroup.quotientAddEquivOfEq (toGraded_ker …)` and
`QuotientAddGroup.quotientKerEquivOfSurjective`. On reductions it is
`toGraded`: `gradeEquiv_reduce` states
`gradeEquiv f hr d (f.reduce v d t _ X) = toGraded f d X`.

`Chart.KPPoint.gradeEquiv_gradeAct` states that, assuming
`IsAdjointCompatible`, `gradeEquiv` carries the leading-term action
`f.gradeAct hr h d` of an element `h` of the full fixer to the graded adjoint
action `gradedAdjoint p.x d` of `g⁻¹ h g` (an element of
`filtrationStabilizer p.x` by `conj_mem_filtrationStabilizer`). The proof
writes the given grade element as a reduction `f.reduce … X`
(`Coordinates.reduce_surjective`), uses `Coordinates.gradeAct_reduce`,
`gradeEquiv_reduce` and `gradedAdjointMap_mk`, and reduces to the identity
`Ad(g⁻¹) (h • X) = Ad(g⁻¹ h g) (Ad(g⁻¹) X)`, which follows from
`genericEquiv_symm_smul` and `GenericLie.adjoint_mul`.
