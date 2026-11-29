# An exponent bound for cocycles of maximal tori in type E₈

`TypeE8MaximalTorusCocycleExponentStatement` says that the sixtieth power of every
cocycle of a maximal torus `T` is trivial on its original finite Galois field cover
`Spec L → Spec K`. Here `T` is maximal in an affine, locally finite-type, simply
connected, absolutely almost-simple group `G` over a field `K` of characteristic
zero. The Cartan hypothesis is given by actual Tits index data with simple
vertices numbered by `CartanMatrix.E 8`. The power is the pushforward of the
cocycle by the group-scheme endomorphism `60 • 𝟙 T`. The fields range over the
same arbitrary universe.

`typeE8MaximalTorusCocycleExponent` proves this bound. `typeE8MaximalTorusCocycleOrder`
proves `TypeE8MaximalTorusCocycleOrderStatement` using \(60=2^2\cdot3\cdot5\).
The order statement is the \(E_8\) case of Platonov and Rapinchuk,
*Algebraic Groups and Number Theory* (1994), §6.8, Proposition 6.21,
printed pp. 375–377, for classes represented on a finite Galois cover.

## Proof

Choose a finite Galois splitting field `E` of `T` and construct Galois pinning
data `d'` over `E` with torus `T` using `GaloisPinningData.ofSplittingField`.
`StarActionFiniteStage.exists_lift` extends these data to the separable closure
of `K` and identifies the corresponding root data. Over the separable closure,
`StarActionIndependence.starActionIndependence` identifies the root datum of the
lift with that of the original Tits index pinning `d.pinning`.

Simple connectedness supplies the spanning hypothesis for the coroots of
`d.pinning` by `splitSimplyConnectedCorootSpanIndependent`, and the given
numbering supplies the Cartan hypothesis of
`E8Casimir.sum_toLinearMap_coroot_smul_root`. Transport its identity along both
root-datum equivalences to obtain
\(\sum_{\alpha} \langle x,\alpha^\vee\rangle\alpha=60x\)
on the character lattice of `T` over `E`.

The character maps \([\alpha]\mapsto\alpha\) and
\(x\mapsto\sum_\alpha\langle x,\alpha^\vee\rangle[\alpha]\) are Galois equivariant
and compose to multiplication by \(60\). The free abelian group on the roots
is a Galois permutation lattice. The theorem
`TypeE7MaximalTorusCocycleOrder.exists_inducedTorus_comp_eq_zsmul` descends the
two maps to \(T\to Q\to T\) with \(Q\) an induced torus and composite
`60 • 𝟙 T`. The pushforward to \(Q\) is trivial by
`TypeE7MaximalTorusCocycleOrder.isTrivial_of_isInducedTorus`, so its further
pushforward to \(T\) is trivial.
