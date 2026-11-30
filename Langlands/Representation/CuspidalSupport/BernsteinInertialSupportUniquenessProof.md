# Uniqueness of the inertial support for the standard Bernstein family: proof

Module `Langlands.Representation.CuspidalSupport.BernsteinInertialSupportUniquenessProof`,
namespace `Langlands.CuspidalSupport`.

## Statement proved

`bernsteinInertialSupportUniqueness` proves
`BernsteinInertialSupportUniquenessStatement.{uF, uV} i ν family` of the module
`Langlands.Representation.CuspidalSupport.BernsteinSupportComparison`. Its binders
are the section variables of that module that the statement uses: a nonarchimedean
local field `F` (`[Field F] [ValuativeRel F] [TopologicalSpace F]
[IsNonarchimedeanLocalField F]`), an affine group scheme `G` over `F` locally of
finite type, a torus morphism `i : T.toGrp ⟶ G`, a cocharacter `ν`, the instances
`[LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]`
and a standard family `family : BernsteinStandardFamily i ν`. The universes `uF` of
the field and `uV` of the representations are arbitrary.

The statement says: if a smooth representation `π` of `G(F)` on a space in universe
`max uF uV` has inertial support `s` and inertial support `t`, then `s = t`. Here
"`π` has inertial support `s`" (`IsBernsteinInertialSupport`) means that `π` is
irreducible and is a subquotient of the normalized induction of some cuspidal datum
of the family whose inertial class is `s`. This is the uniqueness half of the
cuspidal-support theorem, Renard VI.5.4 (David Renard, *Représentations des
groupes réductifs p-adiques*, French edition dated 9 July 2026, registered as
`renard-2026-representations-groupes-reductifs-padiques`, VI.5.4, printed
pp.173–175 / PDF pp.179–181), read at the level of inertial classes.

## Proof

The theorem is the application of
`bernsteinInertialSupportUniqueness_of_represented` (module
`Langlands.Representation.CuspidalSupport.BernsteinSupportAssociationReduction`)
to `RepresentedParabolic.leviSupercuspidalInductionAssociation` (module
`Langlands.Representation.Exponents.LeviSupercuspidalInductionAssociationProof`),
the Library's proof of `LeviSupercuspidalInductionAssociationStatement`, Renard
VI.5.4 for parabolics given as represented subgroup schemes. That theorem is
universe polymorphic and is used at universes `.{uF, max uF uV}`. No hypothesis is
added.

`bernsteinInertialSupportUniqueness_of_represented` argues as follows. Let `π`
have inertial supports `s` and `t`, witnessed by cuspidal data `a` and `b` whose
normalized inductions both have `π` as an irreducible subquotient.

1. `bernsteinCuspidalSupportAssociation_of_represented` compares the normalized
   induction of each datum with the induction along the corresponding represented
   parabolic, and uses that the inducing representation of a datum is
   supercuspidal (`BernsteinCuspidalDatum.isSupercuspidal`). The common
   irreducible subquotient `π` then lets represented VI.5.4 conclude that `a` and
   `b` are associated: an algebraic conjugacy of their standard Levi subgroups
   carries the representation of `b` to one isomorphic to the representation of
   `a` (`AreBernsteinCuspidalDataAssociated`).
2. `bernsteinInertialSupportUniqueness_of_association` (module
   `BernsteinSupportComparison`) turns association into inertial relation with the
   trivial unramified twist (`AreBernsteinCuspidalDataAssociated.inertia`), and
   `bernsteinInertialClass_eq_iff` identifies the inertial classes of `a` and `b`.
   Hence `s = t`.

The module activates the local instances of `BernsteinSupportComparison` (the
affineness of `G`, the topology on `G(F)` and the instances on the standard Levi
subgroup schemes) with `attribute [local instance]`, so the theorem's type is the
statement elaborated with the same instances.

The module also removes the instance `CategoryTheory.catToReflQuiver` locally, so
that the morphism type `T.toGrp ⟶ G` of the binder `i` is elaborated through
`Category.toCategoryStruct`, as in `BernsteinSupportComparison`; the theorem's type
is then syntactically the statement applied to its binders.
