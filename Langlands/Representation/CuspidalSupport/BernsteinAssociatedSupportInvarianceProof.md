# Invariance of induction constituents under association, for the standard Bernstein family: proof

Module `Langlands.Representation.CuspidalSupport.BernsteinAssociatedSupportInvarianceProof`,
namespace `Langlands.CuspidalSupport`.

## Statement proved

`bernsteinAssociatedSupportInvariance` proves
`BernsteinAssociatedSupportInvarianceStatement.{uF, uV} i ν family` of the module
`Langlands.Representation.CuspidalSupport.BernsteinSupportComparison`. Its binders
are those of the statement, in the same order:

- a nonarchimedean local field `F` (`[Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]`);
- an affine group scheme `G` over `F` (`[IsAffineHom G.X.hom]`);
- a torus morphism `i : T.toGrp ⟶ G` and a cocharacter `ν`;
- the instances `[LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]`;
- a standard family `family : BernsteinStandardFamily i ν`.

The section variable `[LocallyOfFiniteType G.X.hom]` is left out with `omit ... in`,
because the statement does not take it. The universes `uF` of the field and `uV` of
the representations are arbitrary.

The statement says: if two cuspidal data `a` and `b` of the family are associated
(`AreBernsteinCuspidalDataAssociated`), then a smooth representation `π` of `G(F)`
on a space in universe `max uF uV` is an irreducible subquotient of the normalized
induction of `a` if and only if it is one of the normalized induction of `b`.
Association here is untwisted: an algebraic conjugacy of the standard Levi
subgroups and an isomorphism of the inducing representations. This is the
association-to-equal-constituents implication of the cuspidal-support theorem,
Renard VI.5.4. The source is David Renard, *Représentations des groupes réductifs
p-adiques*, French edition dated 9 July 2026, registered as
`renard-2026-representations-groupes-reductifs-padiques`: VI.5.4, printed
pp.173–175 / PDF pp.179–181.

## Proof

The theorem applies `bernsteinAssociatedSupportInvariance_of_represented` (module
`Langlands.Representation.CuspidalSupport.BernsteinSupportInvarianceReduction`) to
`RepresentedParabolic.leviSupercuspidalInductionAssociation` (module
`Langlands.Representation.Exponents.LeviSupercuspidalInductionAssociationProof`).
The latter is the Library's proof of `LeviSupercuspidalInductionAssociationStatement`,
which is Renard VI.5.4 for parabolics given as represented subgroup schemes. That
theorem is universe polymorphic and is used at universes `.{uF, max uF uV}`. No
hypothesis is added.

`bernsteinAssociatedSupportInvariance_of_represented` argues in three steps:

1. `bernsteinStandardWitness_of_association` turns the conjugacy and isomorphism
   given by association into a witness in the form represented VI.5.4 uses.
2. Both inducing representations are irreducible and supercuspidal
   (`BernsteinCuspidalDatum.isSupercuspidal`). Represented VI.5.4 then says that the
   inductions along the two represented standard parabolics have the same
   irreducible subquotients (`bernsteinStandardSubquotient_iff_of_witness`).
3. The normalized induction of each datum is isomorphic to the induction along its
   represented standard parabolic (`bernsteinRepresentedInductionIso`), so the
   equivalence passes to the normalized inductions of `a` and `b`.

The module activates the local instances of `BernsteinSupportComparison` with
`attribute [local instance]`: the affineness of `G`, the topology on `G(F)` and the
instances on the standard Levi subgroup schemes. The theorem's type is therefore
the statement elaborated with the same instances.

The module also removes the instance `CategoryTheory.catToReflQuiver` locally. The
morphism type `T.toGrp ⟶ G` of the binder `i` is then elaborated through
`Category.toCategoryStruct`, as in `BernsteinSupportComparison`, and the theorem's
type is syntactically the statement applied to its binders.
