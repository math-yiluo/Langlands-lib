# Compact open subgroups meet finitely many Bernstein components: proof

Module `Langlands.Representation.CuspidalSupport.CompactOpenInertialFinitenessProof`,
namespace `Langlands.CuspidalSupport`.

`compactOpenInertialFiniteness` proves `CompactOpenInertialFinitenessStatement`, the
"more precisely" part of the theorem of Renard VI.10.6. For a standard family and a
compact open subgroup `K` of `G(F)`:

1. the set of inertial classes that are the inertial support of an irreducible
   representation with a nonzero `K`-fixed vector is finite;
2. if a cuspidal datum `a` supports an irreducible representation with a nonzero
   `K`-fixed vector, so does every datum `b` inertially related to `a`.

The statement writes "has a nonzero `K`-fixed vector" as an explicit vector. The
proof works with nontriviality of the fixed space
`fixedVectors π.representation K.toSubgroup`, and
`SmoothRep.nontrivial_fixedVectors_iff_exists_ne_zero` translates between the two
forms.

## Finiteness of the inertial classes

`bernsteinInertialSupport_fixedVectors_finite` proves the first conjunct.

Let an irreducible subquotient of the normalized induction of a cuspidal datum have
a nonzero `K`-fixed vector. Compact averaging lifts nonvanishing of the fixed space
to the induction itself, by `SmoothRep.nontrivial_fixedVectors_of_isSubquotient`.

For each standard Levi, `exists_leviFixedVectorDetection` uses
`finiteInductionFixedVectorVisibility` and compactness of the parabolic quotient to
choose a finite set of compact open subgroups of the literal Levi, and pulls them
back to the rational points of the represented Levi scheme by
`leviRationalPointHomeomorph`. A nonzero `K`-fixed vector in the induction of `ρ`
implies a nonzero fixed vector of `ρ` at one of those levels. This is the detection
form of Lemma III.2.2.

At each detecting level, `leviCuspidalInertia_fixedVectors_finite` transports
cuspidality from the literal Levi to the represented Levi scheme by
`rationalLeviCuspidalityTransport`, and applies the finiteness assertion of
Remark VI.3.4, `RationalCuspidalInertiaFinitenessStatement`, on that Levi: finitely
many inertia classes of irreducible cuspidal representations have a nonzero vector
fixed by a given compact open subgroup. That assertion is a hypothesis of the
lemma. The main proof supplies it from
`rationalCuspidalInertiaFiniteness_of_jointBasis`, with the norm-kernel twist
equivalence `rationalNormKernelTwistEquivalence` and the joint special compact
basis `jointSpecialCompactBasisExistence`. The remaining input, fixed-level
finiteness on the norm kernel, is obtained by putting Haar measure on the open
rational norm kernel and applying
`CompactCoefficientClass.fixedStratum_finite_of_uniformSupport` to
`rationalNormKernelUniformSupport`.

There are finitely many subsets of the simple roots, and finitely many detecting
levels for each subset. Every inertial class visible at `K` thus has a datum whose
pair (standard Levi, inertia class of the inducing representation on that Levi)
lies in a finite set. By `isBernsteinInertiaRelated_of_leviInertiaClass_eq`, two
data with the same pair are inertially related, so each pair determines at most one
Bernstein inertial class. The set of the first conjunct is contained in a finite
union of subsingletons.

## Stability under inertia

`bernsteinCuspidalSupport_fixedVectors_of_inertiaRelated` proves the second
conjunct.

Let `a` and `b` be inertially related and let `π` be an irreducible subquotient of
the induction of `a` with a nonzero `K`-fixed vector. The proof replaces the
representation of `a` by an unramified twist on the same Levi
(`Jacquet.bernsteinInertiaRepresentativeOnSourceLevi`), obtaining a datum `d` that
is associated to `b` without twist. Compact averaging gives a nonzero `K`-fixed
vector in the induction of `a`.
`nontrivial_inductionFixedVectors_iff_of_rationalInertiaRelated` states that
nonvanishing of the `K`-fixed space of a normalized induction from a fixed standard
Levi does not change under unramified twists of the inducing representation; this
passes nonvanishing to the induction of `d`.
`SmoothRep.hasFixedVectorConstituent_of_nontrivial` then finds an irreducible
subquotient `τ` of the induction of `d` with a nonzero `K`-fixed vector.

Finally `τ` is a subquotient of the induction of `b`: associated cuspidal data have
normalized inductions with the same irreducible subquotients
(`BernsteinAssociatedSupportInvarianceStatement`).
`bernsteinAssociatedSupportInvariance_of_represented` derives this for the standard
family from Renard VI.5.4 for represented parabolics, which is the theorem
`RepresentedParabolic.leviSupercuspidalInductionAssociation`.

## Relation to the source

Renard's proof observes that a cuspidal support `(M, ρψ)_G` lies in `Ω(G)_K` if and
only if `i_P^G(ρψ)^K ≠ 0`, that this condition does not depend on the unramified
character `ψ` by Lemma III.2.2, and that finiteness follows from Remark VI.3.4.
The implemented proof follows the same route. The step from one parabolic to
another with a conjugate Levi, implicit in the source's use of the cuspidal
support, is made here by VI.5.4.

## Source

David Renard, *Représentations des groupes réductifs p-adiques*, French edition
dated 9 July 2026, VI.10.6, Theorem and its proof, printed pp.213–214 /
PDF pp.219–220, with Lemma III.2.2, Remark VI.3.4 and Theorem VI.5.4. The registered
source ID is `renard-2026-representations-groupes-reductifs-padiques`, SHA256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`.
