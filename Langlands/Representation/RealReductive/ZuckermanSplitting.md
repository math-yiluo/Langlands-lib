# Central splittings on Zuckerman cohomology

`GKModule.HasCentralSplitting M N χ` means that $N$ is a split quotient
of $M$ by intertwiners of both actions. Its projector on $M$ is the action
of an enveloping center element $e$ with $χ(e)=1$.

`Zuckerman.gkModule` packages `Zuckerman.pairModule` as a `GKModule`.
For an inner-type group, `hasCentralSplitting_gkModule` carries any
`HasCentralLieSplitting` of coefficient modules to a central splitting
of the corresponding Zuckerman modules, in every degree and for every
relative subalgebra of the complexified compact Lie algebra.

The proof uses the cohomology construction in `ZuckermanCohomology`.
Postcomposition by a Lie intertwiner preserves representative functions
and intertwines the diagonal actions. The resulting cohomology map
intertwines right translation and the twisted Lie action. The proof checks
commuting squares and left inverses on cocycle representatives and passes
them to the quotient. For the other composite, `inducedLie_lift_mkQ` in
`ZuckermanCentralCharacter` computes the enveloping action on cocycle
values. At each compact group element the twisted action applies the
adjoint automorphism to $e$. This fixes $e$ by the inner-type hypothesis,
so the same central element gives the descended projector.
