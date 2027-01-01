# Existence of global auxiliary data with attached kernel character

The construction of auxiliary data in Arthur, *A stable trace formula I*,
§4, p. 58, requires an extension on the dual side as well as a central
extension of groups. `Realization.QuasiSplitAuxiliary.Attached.existence`
proves `Attached.ExistenceStatement` by applying `attached_of_family` to
`Realization.AuxiliaryFamily.existence`. The proof uses the dual realization
`zDual` and the surjectivity
on cohomology from the argument of Kottwitz and Shelstad, *Foundations of
twisted endoscopy*, §2.2, Lemma 2.2.A.

`Setting.WeilModel.t2Space` supplies the separation property needed for
`zDual`. The underlying topological space of each relative Weil
group is homeomorphic to the product of the idèle class group with a finite
discrete Galois group. The former is Hausdorff by
`Rigid.Global.LevelFirst.t2_ideleClasses`. Thus the product of all the
relative groups is Hausdorff, as is its subgroup of coherent families.
The identification of Weil groups transports this property to the setting.

`lifts_of_splitting` takes the matrix dual model, dual realization and
central projection from `zDual`. The identities for the old centre,
the section, the Galois action and the pointwise lifts give the hypotheses
of `zPairGlobalSplitting`. Its finite quotient factors through the
Galois group and acts algebraically on the new centre. The factorization
through the projection in the setting becomes one through the absolute
Weil group by `Setting.WeilModel.lies_over`. Applying `globalZPairLift`
with this factorization and the arithmetic family of fundamental classes
gives `InducedCentre.HasLift`. Now `hom_of_splitting` gives the homomorphism
of z-pairs.

`attached_of_family` first uses `unramifiedZExtension` to choose
a z-extension whose kernel is unramified wherever the realized group is.
Its source inherits quasi-splitness by `zExtensionQuasiSplit`, so the
geometric construction gives both global K-families with the chosen
z-extension on their distinguished components. The embedding and the central dual
projection just constructed allow `realize` to attach the character using
the normalized pairing. The attachment records the dual projection,
factorization of the parameter and equality of the paired character with
the kernel character. The same auxiliary datum works in both conclusions
and is chosen before the exceptional set.

At a finite place outside such a set, `zExtensionUnramified` gives
unramifiedness of the source from that of the realized group and the kernel. The family
then supplies all four geometric conditions. `fundamentalGroupInertia`
applied to the source and the closure map of the ambient setting gives
the fixed-point condition needed by `realize`. Together with unramifiedness
of the datum this gives the last condition on the auxiliary embedding.
