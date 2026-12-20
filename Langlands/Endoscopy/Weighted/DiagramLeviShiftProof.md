# The central translation in the inner Levi: proof

Module `Langlands.Endoscopy.Weighted.DiagramLeviShiftProof` proves
`Langlands.Endoscopy.Weighted.DiagramLeviShiftStatement` (module
`Langlands.Endoscopy.Weighted.DiagramLeviShift`) as the theorem
`Langlands.Endoscopy.Weighted.diagramLeviShift`.

The theorem `DiagramLeviShiftProof.diagramLeviShift_of` proves the implication

`DiagramLieCoverStatement → DiagramLeviCoverStatement → DiagramLeviShiftStatement`,

and `diagramLeviShift` applies it to the Library proofs
`Langlands.Endoscopy.Weighted.diagramLieCover` (module
`Langlands.Endoscopy.Weighted.DiagramLieCoverProof`) and
`Langlands.Endoscopy.Weighted.diagramLeviCover` (module
`Langlands.Endoscopy.Weighted.DiagramLeviCoverProof`). The proof also uses the Library
theorems `diagramInnerClass` (proof of `DiagramInnerClassStatement`) and
`stableToralClassRational` (proof of `StableToralClassStatement`), and the lemmas
`StableToralClassProof.orbit_eq_of_mem` and `StableToralClassProof.fixed_of_mem`.
The lemmas below are in the namespace
`Langlands.Endoscopy.Weighted.DiagramLeviShiftProof`.

Notation: `dTP` is `diagramToralPoint`, the toral point of a cocharacter vector
`K ⊗ Y` obtained from the root datum pairing; `D` is a `DiagramShiftData I n`, with
lattice map `D.inner : Y(ḡ) ≃ Y(n)` and central map `D.center`.

## Lattice lemmas

- `toralPoint_injective`: `dTP` is injective. A basis of the weights and the dual
  basis of the coweights (through the perfect pairing) identify `dTP` with the
  coordinate isomorphism of the scalar-extended basis.
- `weylPoint_of_root` and `eq_of_orbit_eq`: a toral point killing every root is
  fixed by each generating reflection `D.datum.reflection i`, hence (induction over
  the subgroup closure) by the whole Weyl group `leviWeyl D Set.univ`. So if the full
  Weyl orbit of `X` equals that of such a point `Y`, then `X = Y`.
- `weylPoint_toral` and `comp_toral`: on cocharacter vectors, `weylPoint` of the
  weight part of a datum automorphism `w` corresponds to the scalar extension of the
  inverse of its coweight part, and composition with an additive map `s : K → K`
  corresponds to `s ⊗ id`.
- `baseChange_comm` and `rTensor_baseChange`: scalar extension preserves
  commutative squares and commutes with `s ⊗ id`.

## Central coordinates

- `twist b s y` is the central coordinate obtained from `y` by the central action
  of the datum automorphism `b` followed by `s ⊗ id`. `changePoint_central` and
  `changePoint_centralVector` show that `changePoint b.weightEquiv s` carries the
  central vector of `y` to that of `twist b s y`.
- `centralVector_root`: a central vector kills every root
  (`DiagramInnerClassProof.diagramToralPoint_central`).
- `centralVector_eq`: if `Z` is a rational central element for the coordinates `y`
  and `y'` (`IsDiagramCentralLie`), the two central vectors have the same full Weyl
  orbit (`orbit_eq_of_mem`), hence are equal by `eq_of_orbit_eq`. No regularity is
  needed. `central_congr` transports `IsDiagramCentralLie` along equal central
  vectors.
- `adjoint_central`: rational conjugation fixes a rational central element `Z`. Its
  scalar extension is fixed by every geometric conjugation (second clause of
  `IsDiagramCentralLie`), the adjoint action commutes with scalar extension
  (`adjoint_naturality`), and scalar extension is injective
  (`Lie.lieKernelMapLinear_base_injective`).

## Transport to the inner Levi

- `subtype_center` and `centralVector_center`: by the field `D.central`, the central
  vector of `D.center.baseChange K y` is `dTP` of the image under `D.inner` of the
  ambient central vector of `y`.
- `center_twist`: by the field `D.star`, `D.center` intertwines the twists by the
  star actions of `ḡ` and of `n`.
- `fixed_center`: if the ambient central vector of `w` has a Galois-fixed Weyl
  orbit, so does the central vector of `D.center.baseChange K w`. A point in the
  orbit of a central vector equals it (`eq_of_orbit_eq`). The fixedness for `ḡ`
  therefore gives an equality of central vectors, which `toralPoint_injective` turns
  into an equality of ambient cocharacter vectors. `center_twist` and
  `centralVector_center` carry this equality to `n`.
- `point_root`: by the field `D.roots`, the root `D.index j` of `n` takes the same
  value on `D.inner` of a cocharacter vector as the ambient root `I.ambient j`.
- `liePoint_eq`: the point `diagramLiePoint p.pin n.pin e x (D.center.baseChange K w)`
  of `DiagramLeviCoverStatement` is `D.point u v w`. Here `e` is the torus map
  `D.inner ∘ C.e ∘ I.inner⁻¹` of `D.torus`, and `x` is the image of the barred
  coordinates of `(u, v)` under `I.inner ∘ C.h`. This uses
  `DiagramInnerClassProof.second_eq`, which splits the second coordinates as
  `C.e (C.h barred) + central part`, and `centralVector_center`.

## The main argument (`diagramLeviShift_of`)

Fix `D`, `u`, `v`, `w` with regular ambient point, a rational central `Zbar` for
`w`, and a nonempty class `U`.

1. Regularity of `D.point u v w`: every root of `n` is `D.index j` for some root `j`
   of `p`, and by `point_root` its value equals that of the ambient root
   `I.ambient j` on the ambient point, which is nonzero.
2. Existence and uniqueness of the transported central element. The ambient central
   vector of `w` has a fixed Weyl orbit (`StableToralClassProof.fixed_of_mem` applied
   to `Zbar`). By `fixed_center` the same holds for `D.center.baseChange K w`. The
   first part of `DiagramLieCoverStatement` for `n` then gives a unique `Z₀` with
   `IsDiagramCentralLie n.pin (D.center.baseChange K w) Z₀`. If `Z` is transported
   through some `w'` (`D.Transports Zbar Z`), then `centralVector_eq` (both `w` and
   `w'` are realized by `Zbar`) and `toralPoint_injective` give equal ambient
   cocharacter vectors for `w` and `w'`. `centralVector_center` and
   `central_congr` then show that `Z` is central for `D.center.baseChange K w`.
   So every transported `Z` equals `Z₀`, and `Z₀` is transported through `w`.
3. For a transported `Z`, the first clause is the centrality just shown.
4. The class identity: by `diagramInnerClass`, `I.classOf U` is the stable class of
   `I.point (L.barredPoint u v)`. That point is `dTP` of the image of the barred
   coordinates under `I.inner ∘ C.h`. The third part of `DiagramLeviCoverStatement`
   for the torus map of `D.torus` (with `liePoint_eq`) gives
   `V = D.shift Z '' I.classOf U`.
5. `D.shift Z` is injective because the differential `Lie.targetMapLinear D.f F` is
   injective (first clause of `HasLeviLieAction` over `F`). Hence `D.shift Z` is a
   bijection of `I.classOf U` onto its image `V`.
6. The conjugacy description of `V` is the third part of `stableToralClassRational`
   for the regular point `D.point u v w`.
7. The conjugation action: since rational conjugation fixes `Z`
   (`adjoint_central`), the equivariance condition for `D.shift Z` is equivalent to
   that for `Lie.targetMapLinear D.f F`. The unique action is then the one given by
   `HasLeviLieAction` over `F` (`existsUnique_congr`).

`diagramLeviShift_of` and `diagramLeviShift` use only the axioms `propext`,
`Classical.choice` and `Quot.sound`.
