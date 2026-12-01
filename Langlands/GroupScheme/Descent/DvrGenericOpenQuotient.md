# The quotient of the generic fibre from field descent

Module `Langlands.GroupScheme.Descent.DvrGenericOpenQuotient`. Let `R → R'` be a faithfully flat
extension of discrete valuation rings, with fraction fields `K = FractionRing R` and
`K' = FractionRing R'`, where `K'` is a `K`-algebra by `FractionRing.liftAlgebra`. Let `G` be a
group scheme over `Spec R'` and `D : Datum (Spec.algebraMap R R') G` an actual Čech descent
datum. The module turns a solution of the restricted datum over the fraction fields into a
cartesian quotient (`InvariantOpenQuotient`) of the generic fibre of `G`.

## Declarations

- `dvrFractionSpec_opensRange`: the range of the open immersion `Spec K' ⟶ Spec R'` is the
  generic open `SmoothDvrCodimensionOneOpen.genericOpen R'` (the complement of the closed
  point). It uses the Library's `dvrFractionSpec_mem_range_iff` and the two-point description of
  the spectrum of a DVR.
- `dvrFraction_square`: `Spec K' ⟶ Spec R' ⟶ Spec R` equals `Spec K' ⟶ Spec K ⟶ Spec R`. This
  is the commutativity of the Library's cartesian square `dvrFractionSpec_isPullback`.
- `Datum.genericDatum`: the datum along `Spec K' ⟶ Spec K` on the base change of `G` to `K'`.
  It is the Library's `Datum.reindex` along this square.
- `genericPart G`: the open `G.X.hom ⁻¹ᵁ genericOpen R'`, the generic fibre of `G`.
  `genericLift G` is its structure map to `Spec K'`, obtained by `IsOpenImmersion.lift`.
  `genericPart_isPullback` says that the generic open is the base change of `G` along
  `Spec K' ⟶ Spec R'` (Mathlib's `IsOpenImmersion.isPullback`).
- `Datum.genericPart_invariant`: the generic open is invariant, since both endpoints of a
  relation arrow lie over the same point of `Spec R` and `Spec R' ⟶ Spec R` is injective.
- `Datum.genericOpenQuotient s`: for a solution `s` of `D.genericDatum`, an
  `InvariantOpenQuotient D (genericPart G)`. Its quotient scheme is the descended group
  `s.obj` over `Spec R`, through `Spec K ⟶ Spec R`. The projection is the identification of the
  generic open with the base change to `K'`, followed by the quotient map of `s`
  (`Solution.schemeProj`). The cartesian square pastes `Solution.schemeProj_square` with
  `dvrFractionSpec_isPullback`. For the relation property, a relation arrow between two
  points of the generic open is sent to the transported point of the generic datum:
  `Datum.move_reindex_fst` and `Datum.move_base` identify it, and the uniqueness of transport
  (`Datum.move_relation`) completes the identification. Then the Library's
  `SchemeSolution.move_proj` shows that the two points have equal quotient images. The base
  points match because `Spec K ⟶ Spec R` is a monomorphism.
- `Datum.genericOpenQuotient_obj_hom`: the structure morphism of the quotient is
  `s.obj.X.hom ≫ Spec.algebraMap R K`.
- `Datum.exists_genericOpenQuotient hF`: here `hF : FieldSmoothGroupSchemeDescentStatement`
  (module `FieldSmoothEffectivityStatement`) is effective descent of smooth, separated,
  quasi-compact group schemes locally of finite type along field extensions (the field case of
  BLR §6.5, Theorem 1). Assume `G` has these four properties over `R'`.
  Then there is an `InvariantOpenQuotient D (genericPart G)` whose structure morphism to
  `Spec R` is smooth, separated, quasi-compact and locally of finite type. `hF` applies to the
  generic datum because the four properties are stable under base change. The quotient
  structure morphism has them because `Spec K ⟶ Spec R` is an open immersion between affine
  schemes.

Provenance: Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), §6.5, proof of Theorem 1,
printed p. 160 (PDF p. 167): "the descent we have to perform is always effective on generic
fibres". Literature ID `bosch-lutkebohmert-raynaud-1990-neron-models`, SHA-256
`16d0701b4192ae9db91d083c1df69c0492b00a994aee7bcb0abca365d859d529`. This module takes the field
case as the hypothesis `hF` and packages its output in the form the rest of the argument uses.
The field case is proved as `FieldSmooth.fieldSmoothGroupSchemeDescent` in the module
`FieldSmoothEffectivityProof`, and `DvrSmoothEffectivityProof` supplies it.
