# Independence of the completion choice

Module `Langlands.Correspondence.Laumon.CompletionSwanIndependence`, namespace
`Langlands.Henniart.Laumon`. Laumon's Swan conductor `s(V) = Σ_λ λ · dim V_λ` of an ℓ-adic
representation (G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et
conjecture de Weil*, Publ. Math. IHÉS 65 (1987), (2.1.2.5); `ladicSwan` in
`Langlands.Correspondence.Laumon.Slopes`, a real `finsum` over all `λ`) is built from the slope
summands `V_λ`. These are defined through the wild inertia group `P`, the upper ramification
groups `G^λ` and the groups `G^{λ+}`. A representation of a group `H` acting through `f : H → Gal(Ω/K)` sees these groups
only through their preimages under `f`. This module records that fact. Together with the
conjugation of completion choices (`CompletionChoiceConjugation`), it reduces the independence
of the local Swan conductor `sw_z(F)` of Laumon (2.2.1) from the completion choice at `z` to a
comparison of two completion data at one place. With that comparison
(`PlaceCompletionDatumComparison`) and the Library's `boundaryStalkInertia`, it proves
`CompletionSwanIndependenceStatement` (`completionSwanIndependence`).

## Results

- `slopeSummand_eq_of_comap_eq`: let `f : H → Gal(Ω/K)` and `f' : H → Gal(Ω'/K')` be
  homomorphisms into the absolute Galois groups of two local fields. If the preimages under `f`
  and `f'` of wild inertia, of `G^{μ+}` and of `G^μ` agree, then the slope-`μ` summands of a
  representation `A` of `H` computed through `f` and through `f'` agree. The definition of
  `slopeSummand` uses `f` only through these three preimages, so the proof rewrites them.
- `ladicSwan_eq_of_comap_eq`: if those preimages agree for every `μ`, then
  `ladicSwan f A = ladicSwan f' A`. `ladicSwan` is the real `finsum` over all `μ` of
  `μ · finrank V_μ`. By the previous lemma the terms at every `μ` agree, so `finsum_congr` gives
  equality of the two `finsum` values. No finiteness of the support is used; when the support is
  infinite both values are `0` by the `finsum` convention.
- `completionSwan_eq_of_map_eq`: let `D` and `D'` be completion data at the same place `Q` of an
  integral scheme (`PlaceCompletionDatum`, from `Langlands.Correspondence.Laumon.EulerPoincare`).
  Suppose their isomorphisms `φ`, `φ'` from the absolute Galois groups of `κ((t))` and
  `κ'((t))` to the decomposition group carry wild inertia, every `G^{μ+}` and every `G^μ` onto
  the same subgroups. Then `D` and `D'` give the same `completionSwan` of every lisse sheaf.
  `completionSwan` is `ladicSwan` along `φ⁻¹`, and the preimage under `φ⁻¹` of a subgroup is its
  image under `φ` (`Subgroup.comap_equiv_eq_map_symm'`), so `ladicSwan_eq_of_comap_eq`
  applies.
- `completionSwan_eq_of_pointCompletionChoice`: assume the Library's
  `BoundaryStalkInertiaStatement`. Let `k` be a finite field of characteristic different from
  `ℓ`, and `X` an integral scheme over `k`, smooth of relative dimension one and locally of finite
  type. Let `F` be a lisse sheaf on a nonempty open `U`, `z` a point of `X` with finite residue
  field, and `c`, `c'` two completion choices at `z`. If any two completion data at the place of
  `c'` give the same `completionSwan` of `F`, then `c` and `c'` give the same `completionSwan`
  of `F`.

  Proof. The point `z` is closed (`Scheme.Hom.finitePoints_eq_closedPoints`) and `ℓ` is
  invertible in `k`. `BoundaryStalkInertiaStatement` then identifies the local monodromies at the
  places of `c` and `c'` with restrictions of the generic monodromy. `Γ(X, c.W)` is a Dedekind
  domain in which the prime of `z` is nonzero (`isDedekindDomain_of_smoothOfRelativeDimension_one`
  and `primeIdealOf_ne_bot_of_smoothOfRelativeDimension_one`, in
  `PointCompletionChoiceExistence`). So `PointCompletionChoice.exists_datum_completionSwan_eq`
  gives a datum at the place of `c'` with the Swan conductor of `c`. The hypothesis compares it
  with the datum of `c'`.

- `completionSwanIndependence_of_comparison`: assume `BoundaryStalkInertiaStatement`. Assume also
  the comparison at one place: two completion data at a prime `Q` of the integral closure of
  `Γ(C, W)` in `K(C)^sep` give the same `completionSwan` of every lisse sheaf, whenever
  `Γ(C, W)` is a Dedekind domain with fraction field `K(C)` and `Q` contains a nonzero element of
  `Γ(C, W)`. Then `CompletionSwanIndependenceStatement` (in `LocalTermsInputs`) holds.

  Proof. Apply `completionSwan_eq_of_pointCompletionChoice`. Its hypothesis is the comparison at
  the place `c'.Q`. There `Γ(X, c'.W)` is a Dedekind domain with fraction field `K(X)`
  (`isDedekindDomain_of_smoothOfRelativeDimension_one`,
  `functionField_isFractionRing_of_isAffineOpen`). The prime of `z` in `Γ(X, c'.W)` is nonzero
  (`primeIdealOf_ne_bot_of_smoothOfRelativeDimension_one`), and a nonzero element of it lies in
  `c'.Q` because `c'.Q` lies over that prime.

- `completionSwanIndependence_of_boundaryStalkInertia`: `BoundaryStalkInertiaStatement` implies
  `CompletionSwanIndependenceStatement`. The comparison at one place required by
  `completionSwanIndependence_of_comparison` is `completionSwan_eq_of_map_eq`. Its three
  hypotheses are `PlaceCompletionDatum.map_localWildInertia_eq`,
  `PlaceCompletionDatum.map_closure_iSup_localAbsoluteUpperRamificationGroup_eq` with the
  predicate `μ < ·` (by definition `upperPlusRamificationGroup`), and
  `PlaceCompletionDatum.map_localAbsoluteUpperRamificationGroup_eq`, all from
  `PlaceCompletionDatumComparison`.

- `completionSwanIndependence`: `CompletionSwanIndependenceStatement` holds. It is
  `completionSwanIndependence_of_boundaryStalkInertia` applied to `boundaryStalkInertia`
  (`BoundaryMonodromyProof`).
