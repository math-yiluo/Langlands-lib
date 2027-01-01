# Descending a fixed inner comparison of quasi-split groups

`Langlands.GroupScheme.quasiSplitInnerAlignment` proves
`QuasiSplitInnerAlignmentStatement`. Its proof retains the corrections used
in Borel descent to compare the resulting rational isomorphism with the
given local family $\varphi$.

Choose the full adjoint quotient $q:G\to A$. The images in $A$ of the
given Galois conjugators give the inner discrepancies on the whole double
cover by `LocalGroupIso.hasInnerDiscrepancy_of_galois`. Choose rational
Borels in $G$ and $H$. On a surjective étale refinement of the given cover,
`LocalGroupIso.borelPreservingRefinement` supplies a source conjugation
making the two Borels correspond. Write $u$ for this first correction.

The lemma `correct_borel` treats the resulting family. The adjoint action
is faithful, so the discrepancies form a cocycle. It takes values in the
stabilizer of the source Borel. To see that it is a coboundary, choose a
maximal split torus whose centralizer is contained in the Borel. The
centralizer is a maximal torus, giving a section for the torus quotient
of the Borel. The construction `adjointBorelExtensionData` gives the
corresponding extension for the stabilizer in $A$. Its unipotent radical
has a filtration with vector bundle quotients, and its torus quotient has
a Weil presentation. The semilocal vanishing theorem
`SectionedQuotientExtension.cocycle_isTrivial_of_semilocal` now provides a
primitive. Its image $f$ in $A$ makes the twice-corrected family independent
of the cover point. The family therefore descends to a $k$-isomorphism $e$.

For each algebraically closed overfield $E/L$, lift the specified
$E$-point of the cover to the refinement and lift the resulting value of
$f$ through $q$ to a point $v\in G(E)$. Both maps are surjective and
locally of finite type. The local formula for the descended isomorphism
shows on every $E$-test scheme that the two corrections act together as
conjugation by $uv$, with $u$ evaluated at the chosen point.
