# Detecting scalar actions through generalized weights

`Langlands.Aubert.General.RepresentedParabolic.temperedSubquotientScalar`
proves `TemperedSubquotientScalarStatement`.

Write $J$ for the normalized Jacquet module and $j$ for the map from the
Levi split component into the Levi point image. Temperedness includes
admissibility of the ambient representation. Applying
`arbitraryParabolicJacquetAdmissibility` gives admissibility of $J$, and
`isAdmissible_of_injective` applied to the inclusion gives admissibility of
$S\subseteq J$. Closedness of the Levi image gives local compactness.
Since $j$ has central image, `CentralDecomposition.admissible_centerFinite`
and `generalizedWeightSpace_iSup_eq_top` show that the generalized weight
spaces for $j$ span $S$.

If every weight space lay in the kernel of the surjection $f:S\to W$,
this kernel would be all of $S$, contradicting $W\ne 0$. Choose $x$ in a
weight space for $\chi$ with $f(x)\ne 0$. Applying
`map_mem_generalizedWeightSpace` first to the inclusion and then to $f$
shows that the same weight survives in $J$ and $W$. The smoothness and
continuity in `isNormalizedJacquetExponent_iff` give an actual normalized
exponent, so the tempered cone condition applies in every presentation.

Finally, if $j(t)$ acts on $W$ as $c$, a nonzero generalized weight vector
$y$ in $W$ satisfies $(c-\chi(t))^d y=0$ for some $d$. Hence
$\chi(t)=c$. The argument makes no choice of a complement to the kernel
of $f$ and uses no scalar action on other directions of the split torus.
