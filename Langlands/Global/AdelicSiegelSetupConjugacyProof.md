# Rational conjugacy of adelic Siegel sets

`Langlands.Global.siegelSetupConjugacy` proves
`Langlands.Global.SiegelSetupConjugacyStatement` for any two algebraic Siegel setups
of a connected reductive group over a number field. The comparison combines the
rational conjugacy of Borel–Tits, *Groupes réductifs*, Théorèmes 4.13(b) and 4.21
with the Siegel domains of Mœglin–Waldspurger I.2.1 and Delorme 2023, (2.3).
The exact conventions for the Siegel point and its modulus are described in the
[statement](AdelicSiegelSetupConjugacyStatement.md).

`exists_siegelSetupChamberTransport` gives one rational conjugator for the parabolics
and tori. Under it, the positive coordinates satisfy the same chamber threshold and
have equal modulus. [Chamber transport](AdelicSiegelSetupChamberTransport.md)

`IsUnipotentRadical.comp_iso` transports the first parabolic's unipotent radical.
Equality of the resulting radical functor with the second one by
`IsUnipotentRadical.range_eq` gives an isomorphism of their representing group
schemes compatible with the ambient inclusions. Each Levi is the full centralizer
of its maximal split torus by the setup hypotheses.
`torusCentralizer_eq_comap_of_iso_square` compares these functors under the same
conjugator, and `SubgroupFunctor.IsRepresentedBy.isoOfComap` gives the isomorphism
of the actual Levis.

The new compact factors are continuous images of the original ones. The unipotent
factor maps by the induced adelic homomorphism, the Levi factor by
`AdelicGroupPoints.mapNormOne` on the norm-one groups, and the compact subgroup by
the ambient inner automorphism. `AdelicGroupPoints.map_innerIso_hom` identifies this
automorphism with conjugation by the principal adelic image \(q\) of the rational
point. The compact right tail becomes \(q\Omega\), while
`RestrictionSplitCentre.canonicalSubgroup_le_center` allows the split-centre
factor to commute with \(q\). Reassembling the factors gives the required Siegel
point on the left translate with its modulus-preserving coordinate.
