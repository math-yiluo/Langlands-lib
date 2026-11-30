# Restricting semilinear action lifts to compact domains and distinguished opens

## Setting

`X`, `Y` and `Z` are objects of `SpaceOverField.{u, v}`, the category of
analytic spaces over varying complete ultrametric fields. `G` is a group
in an arbitrary universe `z` with a topology, and `ρ : G →* Aut X` is a
homomorphism. For an arrow `f : Y ⟶ X`, a `SemilinearActionLift ρ f`,
defined in `SemilinearActionLifts`, consists of an open subgroup
`subgroup` of `G`, a homomorphism `action` from that subgroup to
`Aut Y` with `IsContinuousSemilinearAction action`, and the equivariance
`(action g).asIso.hom ≫ f = f ≫ (ρ g).asIso.hom` for every `g` in the
subgroup.
`IsContinuousSemilinearAction`, defined in `SemilinearAnalyticContinuity`,
says that every function test with positive bound on an affinoid probe
holds for group elements in a neighbourhood of `1`. Subgroups carry the
subspace topology.

For the last two declarations, `K` is a complete ultrametric field in
universe `u`, `A` is an object of `K.CompatibleCategory.{u, v}`, `S` is
its saturation and the ambient object is `withField K (Q.obj A)`, with
`Q` the localization functor; `G` is a topological group, and
`b : SemilinearActionLift ρ p` is a given lift along an arrow
`p : withField K (Q.obj A) ⟶ X`. The arrow `p` is arbitrary; it is not
assumed quasi-étale. For an analytic domain `D` of `S`,
`semilinearDomainArrow A D` is the arrow, with identity field map, from
the domain object of `D` (module `SemilinearCompactDomainAction`) to the
ambient object. No Hausdorff assumption is made.

## Declarations

`SemilinearActionLift.compOverSubgroup l j H a ha hj` takes a lift
`l : SemilinearActionLift ρ f`, an arrow `j : Z ⟶ Y`, an open subgroup
`H` of the acting subgroup of `l`, a homomorphism `a : H →* Aut Z` with
`ha : IsContinuousSemilinearAction a`, and
`hj : (a g).asIso.hom ≫ j = j ≫ (l.action g).asIso.hom` for all `g` in
`H`. It is
the `SemilinearActionLift ρ (j ≫ f)` whose acting subgroup `N` is the
image of `H` in `G`; `N` is open because the inclusion of the open
subgroup of `l` into `G` is an open map. Its action is `a` composed
with the inclusion of `N` into `H`, which is continuous, so the action
is continuous by `IsContinuousSemilinearAction.comp`. The equivariance
for `j ≫ f` composes `hj` with the equivariance of `l`. This
declaration uses neither a group topology nor a presentation.

`SemilinearActionLift.restrictCompactDomain A b D hD` takes an analytic
domain `D` of `S` with `hD : IsCompact D.carrier`. It is
`b.compOverSubgroup (semilinearDomainArrow A D) H a ha hj`, a lift along
`semilinearDomainArrow A D ≫ p`, where `H` is
`compactDomainOpenStabilizer A b.action b.continuousAction D hD`, the
open stabilizer of `D` in the acting subgroup of `b` under its point
action (module `SemilinearCompactNeighborhoods`), `a` is
`compactDomainAction`, the action of that stabilizer on the domain
object by restriction, `ha` is its continuity
`isContinuousSemilinearAction_compactDomainAction`, and `hj` is
`compactDomainAction_comm`.

`SemilinearActionLift.restrictDistinguishedOpen A b U hU` assumes in
addition that the space of `A` is compact
(`[CompactSpace A.presentation.space]`). It takes a subset `U` of the
space of `A` with `hU`, the condition
`SaturatedAtlasPresentation.IsDistinguishedOpen` that `U` is open and
its complement is an analytic domain of `S`. It is the lift along
`semilinearDomainArrow A (distinguishedOpenDomain A U hU) ≫ p` given by
`compOverSubgroup` with `distinguishedOpenOperators A U hU`, the open
stabilizer in the acting subgroup of `b` of the complement of `U`
(compact as a closed subset of a compact space), and with
`distinguishedOpenAction`, its continuity and its commuting square, all
from `SemilinearDistinguishedOpenAction`. Here
`distinguishedOpenDomain A U hU` is `U` as an open analytic domain of
`S`.

## Scope

The lift on the ambient object is an input: the module does not prove
that a semilinear action extends to an open subgroup along a
quasi-étale morphism with compact source (the Key Lemma), and `p` is
arbitrary. It does not prove that the restricted lifts are independent
of choices, that two restrictions agree on a smaller open subgroup, or
that the acting subgroup is maximal; each acting subgroup is the image
of a stabilizer in the acting subgroup of the given lift.

## Source

V. G. Berkovich, *Étale equivariant sheaves on p-adic analytic spaces*,
unfinished manuscript (1995–1996), §1.4, p. 7 (PDF p. 7), the paragraph
before Definition 1.4.1: by the Key Lemma 7.2 of the manuscript's
reference [Ber3], the action of `G` on `X` extends to a continuous action
of an open subgroup `G_Ū` on `Ū` for a quasi-étale morphism `Ū → X` with
compact `Ū`; a distinguished étale morphism is a composite `U ↪ Ū → X`
with `U` an open subset of `Ū` whose complement is an analytic domain;
since `Ū \ U` is a compact analytic domain, `U` is invariant under an
open subgroup `G_U ⊂ G_Ū`, and the action of `G` extends to a
continuous action of `G_U` on `U`. `restrictDistinguishedOpen` is the
last step for a supplied lift on `Ū`, with the image of the stabilizer
of the complement as `G_U`. §1.1, pp. 1–2 (PDF pp. 1–2), assumes all
analytic spaces Hausdorff, defines the topology on automorphism groups
by finite families of compact analytic domains `U_i`, functions and
bounds with `σ(U_i) = U_i`, and defines continuous actions;
`restrictCompactDomain` restricts a lift to such a compact domain
through its stabilizer. The module does not assume the Hausdorff
property.

The manuscript calls the extended actions canonical and compares two
representations of a distinguished morphism on a smaller open
subgroup; the module proves neither statement. The composition of
lifts along an equivariant arrow is derived.
