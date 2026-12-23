# Unit contributions and finite products of auxiliary blocks

This is a consequence of the convex hull definition of Arthur's weights and the measured splitting construction. It describes the unit contribution needed when separating the places in a product of local integrals.

`HeightBlock.ConstantHeights` requires the heights on all parabolics to coincide wherever the density is nonzero, almost everywhere in each class. The common height may depend on both the class and the integration variable. For a face, a parabolic extending it exists. The projected convex hull of the corresponding vertices is therefore a singleton. In a nonzero relative space it has volume zero. This proves `HeightBlock.faceValue_zero` by integration and summation over the classes. By descent and the bottom mass formula, `LeviBlock.value_of_constant` gives zero at every strict enlargement of the base Levi and the unweighted mass at the base.

`LeviBlock.point` realizes this pattern for any prescribed complex mass. It uses one class, one point of Dirac measure one, a constant density and zero heights. Positivity of the orthogonal set follows with all differences zero. Each face integrand is constant, hence integrable. At the base the relative volume is one, giving the prescribed value, and the preceding vanishing gives descent at all other Levis.

`LeviBlock.auxiliaryProduct` takes a finite list of measured blocks on a root row with the required lower rows. It uses the point of mass one for an empty list and the measured product for each successive factor. Induction using `LeviBlock.product_bot` gives the product of the individual base values. In particular, nonvanishing of each of them implies nonvanishing for the list, including the empty list.
