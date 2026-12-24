# Conjugate-dual Weil columns under the pinned twist, quadratic case

The pair count in the proof of AGIKMS Proposition 4.1.3 uses that the pinned twist of
`GL_N(E)` sends the supercuspidal representation attached to an irreducible Weil class to
the representation attached to its image under the duality `r.weilDual` of the row. In the
module `Langlands.Endoscopy.CoTempered.MixedWeilColumns` this is the hypothesis `hmatch` of
`GeometricColumn.weilColumns`. The module `Langlands.Endoscopy.CoTempered.MixedColumnMatch`
proves it for a row without a quadratic lift. This module proves it for a row with a
quadratic lift `s`. In that case `r.σ` is the nontrivial automorphism of `E/F` and
`r.weilDual` is the conjugate dual `s.conjugateDual`. Together the two cases give
`RowContext.matched_weilDual` for every supercuspidal correspondence `c₀`.

The proof goes through the compatibility of a supercuspidal correspondence with Galois
conjugation, `Henniart.Extension.galoisConjugate_of_isSupercuspidalCorrespondence` in
`Langlands.Correspondence.SupercuspidalGaloisEquivariance`. That theorem is stated for a
cyclic step of prime degree, so the first part of this module presents the quadratic field
of a lift as such a step.

## The quadratic field as a cyclic step

Let `s : QuadraticWeilLift F E`, so that `E` has degree 2 over `F` (`s.degree`).

- `QuadraticWeilLift.isGalois` and `QuadraticWeilLift.card_gal`: for the algebra structure
  of the literal inclusion `intermediateEmbedding F E`, the field
  `E.asPadicField` is Galois over `F` with a Galois group of order 2. A quadratic
  extension in characteristic zero is Galois, and the order of its Galois group is the
  degree (`IsGalois.card_aut_eq_finrank`).
  `FiniteGaloisTower.extensionAlgebra_intermediateEmbedding` identifies the algebra
  structure with that of `E.field` over `F`.
- `QuadraticWeilLift.cyclicStep` is the resulting `Henniart.Numerical.CyclicPrimeStep` of
  degree 2, with base `F`, top `E.asPadicField` and embedding `intermediateEmbedding F E`.

## The lift as a Galois element

- `QuadraticWeilLift.conjugator` is the element of the Weil group of `F` that corresponds
  to `s.w⁻¹` under `galoisConjugationWeil F (intermediateClosureCorrection F E)`.
- `QuadraticWeilLift.standaloneWeilEquiv_conjugation`: conjugation by `conjugator` on the
  standalone Weil group of `E` (`finiteGaloisWeilConjugation`) corresponds under
  `standaloneWeilEquiv F E` to the action `s.action`, `x ↦ w⁻¹ x w`, on the Weil subgroup
  of `E`. The proof uses `extensionWeilMap_finiteGaloisWeilConjugation` and the
  multiplicativity of `galoisConjugationWeil`.
- `QuadraticWeilLift.galoisElement` is the image of `conjugator` in the Galois group of
  `cyclicStep` under `finiteGaloisQuotient`. `galoisElement_ne_one`: it is nontrivial. The
  kernel of `finiteGaloisQuotient` is the image of the Weil group of `E`
  (`finiteGaloisQuotient_ker`). An element of that image equal to `conjugator` would put
  `s.w` in the Weil subgroup of `E`, against `s.outside`.
- `QuadraticWeilLift.galoisRingEquiv` is the Galois element as a ring automorphism of
  `E.asPadicField`. `galoisElement_apply`: for every nontrivial `σ : E.field ≃ₐ[F] E.field`
  the Galois element acts on `E.field` as `σ`, since a group of order 2 has a single
  nontrivial element.

## The conjugate-dual geometric column

- `GeometricColumn.conjugation s` is the conjugation by `conjugator` on the standalone Weil
  group of `E`.
- `GeometricColumn.conjugateDual` sends a geometric representative `B` of the Weil class
  `b` to a geometric representative of `s.conjugateDual b`. It is the dual of the
  restriction of `B.X` along `conjugation s`. The class `s.conjugateDual b` is the dual of
  the restriction of `b` along `s.action`, so the character of its chosen representative at
  `w` is the character of the representative of `b` at `(s.action w)⁻¹`. With
  `Representation.char_dual` and `standaloneWeilEquiv_conjugation`, this gives the trace
  condition.
- `GeometricColumn.datum_conjugateDual`: the cuspidal datum of `B.conjugateDual s` is
  `cuspidalDatumOf` of the dual (`continuousIrreducibleDualEquiv`) of the Weil conjugate
  `Henniart.Numerical.weilConjugate s.cyclicStep s.conjugator` of the Weil class of `B`, in
  the same rank (`rank_dual`).

## The quadratic match

`RowContext.matched_conjugateDual` assumes `r.lift = some s` and that `c₀` is a
supercuspidal correspondence (`IsSupercuspidalCorrespondence`). For geometric columns `B` of
`b` and `C` of `s.conjugateDual b` it proves `r.Matched (B.datum c₀) (C.datum c₀)`:

1. Since `r.lift ≠ none`, `r.σ ≠ 1` (`r.trivial`), so by `galoisElement_apply` the Galois
   element acts on `E.field` as `r.σ`.
2. By `GeometricColumn.datum_eq` and `datum_conjugateDual`, the datum of `C` is that of the
   dual of the Weil conjugate. The dual compatibility of `c₀`
   (`supercuspidalDualCompatibility_iff`) and
   `galoisConjugate_of_isSupercuspidalCorrespondence` show that it has the rank of
   `B.datum c₀`, with class `supercuspidalDual` of the Galois conjugate
   `s.cyclicStep.galoisConjugate s.galoisElement` of the class of `B.datum c₀`.
3. The Galois conjugate is represented by the pullback `SupercuspidalRep.fieldPullback`
   along `galoisRingEquiv` of the representative of `B.datum c₀`. Its continuity and that
   of its inverse come from `VirtualRepresentation.PadicSupercuspidal.continuous_algEquiv`.
   `GeneralLinear.SupercuspidalClass.contragredient_isoClass_eq_isoClass_iff` then gives an
   equivalence between the smooth contragredient of this pullback and the representative
   of `C.datum c₀`.
4. `glTwist r.σ` is `Shimura.KottwitzDual.twist` followed by the entrywise action of the
   Galois element (`entrywiseAut_twist`, `fieldEquiv_apply`, and step 1). So the pullback
   of the representative of `B.datum c₀` along `glTwist r.σ` is the pullback of the
   Galois-conjugate representative along the twist.
   `twist_equiv_smoothContragredient` makes this equivalent to its smooth contragredient.

`RowContext.matched_weilDual` assumes only that `c₀` is a supercuspidal correspondence and
proves `r.Matched (B.datum c₀) (C.datum c₀)` for every geometric column `C` of
`r.weilDual b`. If there is no lift, it applies `matched_weilDual_of_lift_none`. If there is
a lift `s`, then `r.weilDual b = s.conjugateDual b` and it applies `matched_conjugateDual`.
