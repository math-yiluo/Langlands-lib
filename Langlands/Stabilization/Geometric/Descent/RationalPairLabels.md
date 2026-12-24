# The label of a simultaneous rational class

`RationalPairs.localPoint` localizes the entire rational Jordan product at the places of $S$. This connects the simultaneous classes of James Arthur, *A stable trace formula I*, §2, (2.4) and (2.6), with the ambient orbital label in *A stable trace formula II*, §1, (1.4).

`RationalPair.InNeutral.commute` factors the neutral inclusion through the full centralizer at each place. Consequently the local conjugator for the unipotent coordinates fixes the target semisimple coordinate. Combining it with the rational conjugator gives a conjugacy on the full products up to the same central translate. The equality in `GlobalCentralExtension.kernel_eq` and the compatibility of the diagonal with central embeddings identify that translate in the global central torus.

With all archimedean places in $S$, `GlobalCentralTorus.heightCorrection` allows a conjugator in the height domain inducing the same action on the point. `SameRationalClass.mem_orbit` thus places the target diagonal point in the source orbit. An orbital class is determined by any one of its points, which proves `orbitalClass_eq` and hence `label_eq` for rows of the invariant expansion. These results concern labels only. Coefficients and choice of Haar measures are separate data.
