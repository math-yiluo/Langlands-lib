# Fibre product domination for attached auxiliary data

`Realization.QuasiSplitAuxiliary.Attached.domination` proves
`DominationStatement` from `AuxiliaryCocycle` over any number field.
It applies `AuxiliaryDualFibre.domination` to five results that supply the
geometric, dual and local parts of the construction.

For attached data \(A,B\) over a single realization, form the fibre product
of the two designated groups over the realized group. Its kernel is the
product of the two original kernels. `GroupScheme.zExtensionQuasiSplit`
gives quasi-splitness of the new group. `Realization.AuxiliaryFamily.existence`
realizes this extension on the designated component of a full family.

`auxiliaryDualFibre` supplies the common dual model and the two standard
injective L-maps \(j_A,j_B\) into it. The maps preserve splitting sections
and commute with the kernel projections via the induced cocharacter maps.
The reduction uses \(j_A\circ\xi_A\) as the new embedding, so the first
comparison cocycle is trivial. The second is the continuous central Weil
cocycle given by the ratio of \(j_A\circ\xi_A\) to \(j_B\circ\xi_B\), in
that order. The kernel parameter pulls back from \(A\) along the first
projection. Normalization of the torus pairing makes the resulting character
automorphic. `AuxiliaryDualFibre.realize` assembles the attached datum and
the two arrows of the pullback comparison.

At a finite place where both inputs are unramified, `zExtensionUnramified`
gives unramifiedness of the base and both kernels. Applying
`inducedTorusProductUnramified` to the kernels and then `zExtensionUnramified`
to the fibre product gives the local hypotheses for the family. The common
lift inherits the inertia condition from the two input lifts. This argument
applies place by place to the same datum, so the choice works for every
common finite exceptional set.
