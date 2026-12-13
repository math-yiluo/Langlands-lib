# Trace character of a generalized block

In the proof of Theorem 12.26 in A. W. Knapp, *Representation Theory of Semisimple Groups* (1986), pp. 460–462, translation selects a generalized infinitesimal character. To compare traces after translation one needs an ordinary eigenvalue equation for the distribution. This module derives it on a full slice from a finite-rank calculation and the compact averaging argument of `TensoringTrace`.

`HasGeneralizedInfinitesimalCharacter R π ξ` requires every Harish-Chandra vector to belong to the joint generalized eigenspace for $ξ$. For each central element and each vector the power killing that vector may depend on both. An admissible Hilbert tensoring image has this property because the embedding intertwines the enveloping actions and its range is the specified generalized eigenspace.

For an averaged test, the integrated operator restricts to a finite-rank endomorphism $S$ of the Harish-Chandra module. The action $P$ of a central element $z$ intertwines both the Lie and compact actions by centrality and inner type. The integrated intertwining theorem gives $SP=PS$. The derivative of the test by $z$ acts on Harish-Chandra vectors by $PS$.

Restrict both operators to the finite-dimensional range of $S$. On this range $P-ξ(z)$ is nilpotent by stabilization of the generalized eigenspaces. The finite-dimensional trace identity for commuting operators therefore gives $\operatorname{tr}(SP)=ξ(z)\operatorname{tr}(S)$. The range trace formula and density of the Harish-Chandra vectors identify these traces with the corresponding Hilbert traces.

`HasGeneralizedInfinitesimalCharacter.trace_central` passes to general tests for which both integrated operators are trace class. Finite weights on the compact group approximate the identity in the trace calculation and central differentiation commutes with the averages. Finally `HasGlobalCharacter.hasDistributionCentralCharacter_of_generalized` transfers the identity to manifold tests and the center in exponential coordinates.
