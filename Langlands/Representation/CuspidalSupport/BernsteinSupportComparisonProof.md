# Induction-defined and Jacquet-defined inertial support agree: proof

Module `Langlands.Representation.CuspidalSupport.BernsteinSupportComparisonProof`,
namespace `Langlands.CuspidalSupport`.

## Statement proved

`bernsteinInductionJacquetSupportComparison` proves
`BernsteinInductionJacquetSupportComparisonStatement.{uF, uV} i ν family` of the
module `Langlands.Representation.CuspidalSupport.BernsteinSupportComparison`. Its
binders are the section variables of that module that the statement uses: a
nonarchimedean local field `F` (`[Field F] [ValuativeRel F] [TopologicalSpace F]
[IsNonarchimedeanLocalField F]`), an affine group scheme `G` over `F` locally of
finite type, a torus morphism `i : T.toGrp ⟶ G`, a cocharacter `ν`, the instances
`[LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]`
and a standard family `family : BernsteinStandardFamily i ν`. The universes `uF` of
the field and `uV` of the representations are arbitrary.

For every inertial class `s` of cuspidal data of the family and every smooth
representation `π` of `G(F)` on a space in universe `max uF uV`, the statement
asserts

`IsBernsteinInertialSupport i ν family s π ↔ IsBernsteinJacquetInertialSupport i ν family s π`.

The left side says that `π` is irreducible and is a subquotient of the normalized
induction of some datum of class `s`. The right side says that `π` is irreducible
and that, for some datum `a` of class `s`, the cuspidal representation of `a`
(transported to the literal standard Levi subgroup of `G(F)`) is a subquotient of
the Jacquet module of `π` along the standard parabolic of `a`. This is the
comparison of the two descriptions of the cuspidal support in David Renard,
*Représentations des groupes réductifs p-adiques*, French edition dated 9 July
2026, registered as `renard-2026-representations-groupes-reductifs-padiques`:
VI.5.4 (printed pp.173–175 / PDF pp.179–181) and VI.7.1 (printed pp.180–181 / PDF
pp.186–187), read at the level of inertial classes.

## Inputs

The proof uses two theorems that the Library proves without hypotheses, both
universe polymorphic and used at universes `.{uF, max uF uV}`:

- `RepresentedParabolic.leviSupercuspidalInductionAssociation` (module
  `Langlands.Representation.Exponents.LeviSupercuspidalInductionAssociationProof`),
  the proof of `LeviSupercuspidalInductionAssociationStatement`, Renard VI.5.4 for
  parabolics given as represented subgroup schemes;
- `RepresentedParabolic.leviInductionNoSupercuspidalSubquotient` (module
  `Langlands.Representation.Exponents.LeviInductionNoSupercuspidalSubquotientProof`,
  imported through the previous module), the proof of
  `LeviInductionNoSupercuspidalSubquotientStatement`, Renard VI.5.2 in the same
  setting.

No hypothesis is added.

## Proof

After `intro s π`, the two implications are proved separately.

**Induction support implies Jacquet support.** Represented VI.5.4 gives
uniqueness of the inertial support through
`bernsteinInertialSupportUniqueness_of_represented` (module
`BernsteinSupportAssociationReduction`).
`bernsteinJacquetInertialSupport_of_support_of_uniqueness` (module
`BernsteinSupportJacquetPresentation`) then concludes: an irreducible `π` has a
datum `b` that both embeds `π` into its normalized induction and has its cuspidal
representation as a quotient of the Jacquet module of `π`
(`exists_bernsteinCuspidalDatum_jacquet_quotient_induction_embedding`); by
uniqueness the class of `b` is `s`, and `b` is the Jacquet witness.

**Jacquet support implies induction support.** Let `a` be a datum of class `s`
whose cuspidal representation is a subquotient of the Jacquet module of the
irreducible `π`.

1. `exists_bernsteinCuspidalDatum_jacquet_quotient_induction_embedding` gives a
   datum `c` such that `π` is a subrepresentation of the normalized induction of
   `c`.
2. The representation `c.representation` lies in its own inertia block
   (`rationalInertiaBlockProperty`): every irreducible subquotient of it is
   isomorphic to it, by `NormalHecke.nonempty_iso_of_isSubquotient` (module
   `RationalSummandEndCenterReduction`) and irreducibility of
   `c.representation`, hence inertia-related to it by
   `IsRationalInertiaRelated.of_iso`.
3. `bernsteinJacquetExclusion_of_inertiaBlock_supercuspidal` (module
   `BernsteinInducedInertiaGeometricExclusion`), applied with represented VI.5.2,
   `τ := c.representation` and its supercuspidality
   (`BernsteinCuspidalDatum.isSupercuspidal`), shows that the cuspidal
   representation of no datum outside the inertia class of `c` is a subquotient
   of a normalized Jacquet module of the induction of `c`
   (`BernsteinJacquetExclusion`).
4. `bernsteinJacquetExclusion_of_isSubquotient` (module
   `BernsteinBlockCharacterizationReduction`) passes this exclusion to the
   subquotient `π`.
5. Since the cuspidal representation of `a` does occur in the Jacquet module of
   `π`, `c` and `a` are inertia-related (proof by contradiction), and
   `bernsteinInertialClass_eq_iff` gives that the class of `c` equals the class of
   `a`, which is `s`. The embedding of step 1 makes `c` the induction witness.

## Lean details

The module activates the local instances of `BernsteinSupportComparison` (the
affineness of `G`, the topology on `G(F)` and the instances on the standard Levi
subgroup schemes) with `attribute [local instance]`, so the theorem's type is the
statement elaborated with the same instances.

The module also removes the instance `CategoryTheory.catToReflQuiver` locally, so
that the morphism type `T.toGrp ⟶ G` of the binder `i` is elaborated through
`Category.toCategoryStruct`, as in `BernsteinSupportComparison`; the theorem's type
is then syntactically the statement applied to its binders.

The theorem is elaborated under `set_option maxHeartbeats 800000` and
`set_option backward.isDefEq.respectTransparency.types false`.
