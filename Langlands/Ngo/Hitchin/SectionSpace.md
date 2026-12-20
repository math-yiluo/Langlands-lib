# Affine space of sections of a linear coefficient scheme

Ngô, *Le lemme fondamental pour les algèbres de Lie* (2010), §4.2.3,
pp. 57–58, defines the Hitchin base by the functor of sections on all test
schemes. A vector bundle presentation of the Chevalley bundle gives a
finite dimensional vector space of sections. This is the base used for
normalization and evaluation in §§5.2–5.3, pp. 92–94.

`SectionSpaceStatement` formulates the representability step for a proper
scheme $X$ over a field $k$. Let $C$ be a scheme over $X$ with a
`LinearStructure C E` for a finite family of modules $E_i$ on $X$. This
identifies points over each $Y\to X$ with tuples of sections of the pulled
back modules, naturally in $Y$. Each $E_i$ is assumed quasicoherent with
finitely generated sections on every affine open. The conclusion
`HasAffineSectionSpace X C` asks for a finite index type $J$ such that
$\mathbb A^J_k$ is of finite type over $k$ and represents `base X C`.
Thus maps to this affine space from any $k$-scheme $S$ classify maps
$X\times_k S\to C$ over $X$, naturally in $S$. No mark on $X$ is needed.

The general form comes from choosing bases for the finite dimensional
spaces of global sections and using flat base change over a field.
`SectionSpaceStatement.of_split` derives the application to
`HasSplitPresentation D C` assuming the general statement. It uses
`SectionCoordinates.coherent_twist` to verify the two module conditions
for each locally free coefficient tensored with a power of $D$. The
finite étale splitting condition and the positivity of the weights are
unnecessary for this step.
