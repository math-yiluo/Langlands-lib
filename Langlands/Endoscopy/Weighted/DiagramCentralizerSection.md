# The geometric normalizer sign for the connected centralizer

The sign calculation for the second geometric word in
Mœglin–Waldspurger I.6.3(13) uses the projection of centralizer roots
onto indivisible directions. `innerPower` is the exponent of $-1$ in
`PinnedArgument.Row.innerSign`. At norm value $1$ it equals the ambient
multiplicity. At $-1$ on a multipliable restriction it is one. It is
zero in the remaining cases.

For an injective map of oriented roots each fibre is empty or a
singleton. The lemma `RootOrientation.Projection.inner_labels` gives the
section label identity if the exponent vanishes on empty fibres and
the transported label on each singleton is the corresponding power
of the common label at $-1$.

Assume a based twist, the centralizer root description at the quotient
torus point in characteristic zero, and `DiagramFolding`.
`centralizer_coroot` uses the single and double cases of the projection,
their norm values and the folding formulas to compute the image of the
centralizer coroot in the ambient lattice. This image is `innerPower`
times the coroot sum on the indivisible restriction. The identification
of the sum with the norm coroot is `corootNorm_eq`.

For compatible actions, positive halves and normalizer maps,
`centralizer_labels` applies the injective projection lemma. It assumes
that the section labels are transported by a given additive evaluation
of the coroot lattice, that the orbit sum evaluates to the common label
at $-1$, and that the row records multipliability. The description of
the image in `centralizer_occurs` settles the empty fibres.
