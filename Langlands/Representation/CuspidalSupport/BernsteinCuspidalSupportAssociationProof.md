# Association of cuspidal data with a common constituent, for the standard Bernstein family: proof

Module `Langlands.Representation.CuspidalSupport.BernsteinCuspidalSupportAssociationProof`,
namespace `Langlands.CuspidalSupport`.

## Statement proved

`bernsteinCuspidalSupportAssociation` proves
`BernsteinCuspidalSupportAssociationStatement.{uF, uV} i ν family` of the module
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

The statement says: if a smooth representation `π` of `G(F)` on a space in universe
`max uF uV` is irreducible and is a subquotient of the normalized inductions of two
cuspidal data `a` and `b` of the family, then `a` and `b` are associated
(`AreBernsteinCuspidalDataAssociated`). Association means that an algebraic
conjugacy of their standard Levi subgroups carries the representation of `b` to a
representation isomorphic to that of `a`, with no unramified twist. This is the
common-constituent implication of the cuspidal-support theorem, Renard VI.5.4.
The source is David Renard, *Représentations des groupes réductifs p-adiques*,
French edition dated 9 July 2026, registered as
`renard-2026-representations-groupes-reductifs-padiques`: VI.5.4, printed
pp.173–175 / PDF pp.179–181.

## Proof

The theorem applies `bernsteinCuspidalSupportAssociation_of_represented` (module
`Langlands.Representation.CuspidalSupport.BernsteinSupportAssociationReduction`) to
`RepresentedParabolic.leviSupercuspidalInductionAssociation` (module
`Langlands.Representation.Exponents.LeviSupercuspidalInductionAssociationProof`).
The latter is the Library's proof of `LeviSupercuspidalInductionAssociationStatement`,
which is Renard VI.5.4 for parabolics given as represented subgroup schemes. That
theorem is universe polymorphic and is used at universes `.{uF, max uF uV}`. No
hypothesis is added.

`bernsteinCuspidalSupportAssociation_of_represented` argues in three steps:

1. It identifies the normalized induction of each datum with the induction along
   the corresponding represented standard parabolic
   (`bernsteinRepresentedInductionIso`), so `π` is a common irreducible subquotient
   of the two represented inductions.
2. The inducing representations of both data are irreducible and supercuspidal
   (`BernsteinCuspidalDatum.isSupercuspidal`), so represented VI.5.4 gives a
   conjugating element and an equivariant isomorphism between the two Levi
   representations (`bernsteinStandardRepresentedWitness_of_common`).
3. `bernsteinStandardAssociation_of_witness` converts this witness into an actual
   `RationalLeviConjugacy` of the standard Levi subgroups, together with an
   isomorphism from the representation of `a` to the pullback of the representation
   of `b`.

The module activates the local instances of `BernsteinSupportComparison` with
`attribute [local instance]`: the affineness of `G`, the topology on `G(F)` and the
instances on the standard Levi subgroup schemes. The theorem's type is therefore
the statement elaborated with the same instances.

The module also removes the instance `CategoryTheory.catToReflQuiver` locally. The
morphism type `T.toGrp ⟶ G` of the binder `i` is then elaborated through
`Category.toCategoryStruct`, as in `BernsteinSupportComparison`, and the theorem's
type is syntactically the statement applied to its binders.
