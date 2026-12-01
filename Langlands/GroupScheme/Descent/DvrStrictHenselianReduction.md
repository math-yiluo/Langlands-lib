# Reduction of DVR descent of smooth group schemes to strictly Henselian covers

This module reduces the proposition `DvrSmoothGroupSchemeDescentStatement` (module
`DvrSmoothEffectivityStatement`; Bosch–Lütkebohmert–Raynaud, *Néron Models*, §6.5,
Theorem 1, group case) to the case where the upper discrete valuation ring is strictly
Henselian. All rings and schemes lie in one universe `u`.

- `flat_quasiCompact_surjective_specMap_algebraMap R R'`: for a faithfully flat algebra
  `R → R'` of commutative rings, the map `Spec R' ⟶ Spec R` is flat, quasi-compact and
  surjective. Flatness and surjectivity come from Mathlib's
  `flat_and_surjective_SpecMap_iff` with `RingHom.faithfullyFlat_algebraMap_iff`.
  Quasi-compactness holds because the source is affine.
- `dvrSmoothGroupSchemeDescent_of_strictHenselian h`: here `h` is the statement of
  `DvrSmoothGroupSchemeDescentStatement` with two extra instance hypotheses on the upper
  ring `R'`: `HenselianLocalRing R'` and `IsSepClosed (ResidueField R')`. The theorem
  derives the full `DvrSmoothGroupSchemeDescentStatement` from `h`.

Proof of the second item. Let `R → R'`, `G` and `D` be given. The Library theorem
`Langlands.CommutativeAlgebra.separableStrictHenselianDvrExtension` gives a faithfully
flat extension `R' → R''` of discrete valuation rings with `R''` Henselian and with
separably closed residue field. Give `R''` the composite `R`-algebra structure. It is
faithfully flat over `R` by `Module.FaithfullyFlat.trans`, and the scalar tower shows
`q ≫ p = Spec.map (algebraMap R R'')` for `p : Spec R' ⟶ Spec R` and
`q : Spec R'' ⟶ Spec R'`. The base change `G'' = q*G` is smooth, separated, locally of
finite type and quasi-compact over `R''`, since these properties are stable under base
change. The refined datum `D.refine q` lives over `q ≫ p`. After rewriting this map as
`Spec.map (algebraMap R R'')`, `h` gives a solution `s` with the four properties. The
module `FpqcReverseRefinement` then turns `s` into the solution
`D.fpqcSolutionOfRefinement q s` of `D` with the same object, because `q ≫ p` is flat,
quasi-compact and surjective by the first item. The four properties are those of `s`.

This reduction is internal: the proof of the theorem in Bosch–Lütkebohmert–Raynaud
(pp. 159–162) works over `R'` directly. With the reduction, a proof of the strictly
Henselian case may use results that need a strictly Henselian base, such as the
Library's `DvrCartierComplementAmpleStatement` (module `DvrCartierComplementAmpleStatement`).
