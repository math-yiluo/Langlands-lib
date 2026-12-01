# The pairing transport of Remarque VII.2.4

This module proves
`Langlands.HarishChandraSchwartz.RationalSourcePairingTransportStatement`
(module `RationalSourceAssociationTransport`). The theorem is
`Langlands.HarishChandraSchwartz.rationalSourcePairingTransport`.

The statement says that, at a special-vertex compact `K`, inversion-invariant
Levi quotient Haar measures normalized by `K` and compact pictures with
compact `K`, every Weyl section comparison datum `C` satisfies
`C.PairingTransportStatement`: if the quotient measures satisfy
`SourceMeasure.IntrinsicQuotientNormalization a mu d`, then for a full index
`t`, an index `q` and a compact Weyl lift `n : C.Lift t q`, the target index
`C.target t q n` and `t` have the same source degree, and for sections `v`,
`w` and an inducing representative `A` of `t` the inverse-formal-degree
pairing of the compared sections at the orbit point of
`C.representative t q n A` equals the pairing of `v` and `w` at the orbit
point of `A`. This is the invariance of the formal degree under the Weyl
lift together with the unitarity of the normalized operators
`°c_{P'|P}(s, ω)` of Lemme V.3.1 of J.-L. Waldspurger, *La formule de
Plancherel pour les groupes p-adiques (d'après Harish-Chandra)* (2003),
printed p. 295.

The binders of the statement that refer to the external compact `K` are not
used: the genericity of `ν`, the compactness of `K`, the Iwasawa pair, the
special vertex, the equations `(d p).compact = K` and the equations
`mu p = (chosenLeviModel p).sourceQuotientHaar (a p) K hK`. The proof works
with the split components `a`, `ha`, the quotient instances and Haar
measures `mu` (with their inversion invariance), the compact pictures `d`
and the comparison datum `C` in scope:

- the split-component hypotheses `ha` identify the split centers of the two
  Levi subgroups conjugate under a Weyl lift
  (`Association.splitCenter_map_leviPointConjugation`);
- the premise `IntrinsicQuotientNormalization` of the conclusion fixes the
  scale of the quotient Haar measures by the compact pictures;
- the field `C.sameCompact` of the comparison datum, used inside
  `SourceMeasure.weylQuotientHaar_map`, says that all compact pictures have
  the same compact, so that the Weyl lift matches the traces of that compact
  on the two Levi subgroups;
- the connected reductivity `hG` and the maximality `hi` of the split torus
  give the modular normalization of every semistandard index
  (`rationalSemistandardModularNormalization hG hi`).

`pairingTransport_of_modularNormalization` proves
`C.PairingTransportStatement` for every comparison datum, given a modular
normalization of every semistandard index.

## Route of the Lean proof

1. `componentPairing_componentOrbitPoint`. At a full index `x`, the
   component pairing `C.componentPairing x v w` at the orbit point of an
   inducing representative `A` is the inverse-formal-degree product form
   `rationalSemistandardFourierFiberForm … x A` of the values of `v` and `w`
   at `A`. This is `SourceForm.pairing_representative` followed by a
   definitional identification.
2. `mk_componentOrbitPoint` and `orbitDegree_eq_representative`. The class
   of the orbit point of every inducing representative `B` of `x` is the
   orbit `x.2` (`mk_discreteSeriesClass_orbitRepresentative`), so the source
   degree `SourceDegree.orbitDegree` of `x` is the formal degree
   `representationFormalDegree` of `B`
   (`SourceDegree.orbitDegree_eq_representationDegree`).
3. `RationalSemistandard.intrinsicWeylFormalDegree_eq`. Under
   `IntrinsicQuotientNormalization`, the formal degree of the target
   representative `C.representative t q n A` equals that of `A`. The lift
   gives a topological group isomorphism `e` from the Levi of `t` to the
   Levi of `q` by conjugation (`Association.leviPointConjugation`), which
   carries the split center of the chosen Levi model of `t` onto that of `q`
   (`Association.splitCenter_map_leviPointConjugation`) and the quotient
   Haar measure of `t` to that of `q` (`SourceMeasure.weylQuotientHaar_map`,
   which uses the normalization). The target representative is the pullback
   of `A` along `e⁻¹` (`InvariantComparison.leviPullback_eq`), and the
   formal degree is invariant under such a pullback
   (`ActualConjugateLeviCoherence.representationFormalDegree_smoothPullback`).
4. `pairingTransport_of_modularNormalization`. For the degrees, take an
   inducing representative `A₀` of `t` (one exists because
   `GlobalSynthesis.componentOrbitPoint_surjective` gives a preimage of a
   point of the orbit) and combine steps 2 and 3 at `A₀` and at
   `C.representative t q n A₀`. For the
   pairing, rewrite both sides by step 1 and the compared sections at `A` by
   `WeylSectionComparisonData.smoothComparison_apply`, and conclude by the
   form half of `rationalSemistandardFourierFiberTransport` (module
   `RationalSemistandardFourierFiberTransportProof`).
5. `rationalSourcePairingTransport`. Introduce the data of the statement and
   apply step 4 with `rationalSemistandardModularNormalization hG hi`
   (module `RationalSemistandardModularNormalizationProof`).

The local instances `pairingTransportParabolicLC` and `pairingTransportLeviLC`
record that the parabolic subgroups and the Levi subgroups of the dynamic
presentations are locally compact, as closed subgroups of `G(F)`.
