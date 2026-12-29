# Ordinary Cartan integrals on compactly supported tests

This is a realization of regular Cartan rows and their chamber extensions
for the ordinary case of the local calculation in Mœglin–Waldspurger,
vol. 1, I.2.4, p. 34 and I.5.2, pp. 120–123. The tests are compactly
supported smooth functions on $^0G$. The indexing uses measured
$\theta$-stable Cartans of a real reductive group satisfying
`IsConnectedRealPoints`, with a positive system and a regular lift.
The definition keeps all the compatible measure choices. The
normalization is the one in `ChamberCayleyNormalization`.

At a regular base point there is an imaginary sector containing zero,
and its open set of regular directions also contains zero. Consequently
`regular_expansion` gives a smooth extension on a full neighborhood there.
The comparison scalar is independent of the Schwartz function.
`smooth_normalized` gives smoothness in exponential coordinates, and
`continuousAt_normalized` uses openness of the Cartan exponential and of
translation to deduce continuity in the Cartan subgroup topology.
`exists_regularForm` takes the degree-zero jet of the extension. Its
linearity and continuity in the Schwartz test follow from `ChamberCayleyJet`.

`RegularPoint.form` composes this functional with the continuous inclusion
of ordinary tests from `ArchSchwartz`. `RegularPoint.orbital` equips the
family with the test topology and a supplied Haar frame. In its quotient
`proj_eq_iff` identifies equality with equality of all the normalized
Cartan integrals. This quotient uses the quotient topology. No identification
of that topology with a topology given by seminorms on Cartans is assumed.

`Source.orbitalRows` works even when the base lift is singular. An
exponential translate supplies the index whenever it is regular. Density
provides a regular point on the same Cartan to make the index function
total elsewhere. Each sector uses only regular translates sufficiently
near zero, so this extra choice drops out of the comparison. Applying
`Rows.chamber` gives a smooth extension and continuous Taylor coefficients
in every such chamber. This construction concerns the Cartan family on
$^0G$ and does not identify it with the full twisted orbital quotient.
