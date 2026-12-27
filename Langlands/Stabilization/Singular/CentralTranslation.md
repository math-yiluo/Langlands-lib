# Central translation in the local pairing

Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §5.6, pp. 380–381, and the proof following (7.5.3), p. 389, use a local duality weight. Conjugation by a lift of an adjoint point changes the transporter cocycle by a cocycle with central values. The present assertion isolates its effect on the weight.

Take a connected reductive $I$ over a nonarchimedean local field $F$ of characteristic zero, a separable closure $K$ and an elliptic maximal torus $T$ of $I$. `CentralTranslationStatement` asserts that the abstract centre of $I(K)$ is contained in the image of $T(K)$. If $z,x,y$ are locally constant Galois cocycles in $I(K)$ with $z$ central valued and $y_\sigma=z_\sigma x_\sigma$, then for every fixed dual centre point $\kappa$,
$$
\langle [y],\kappa\rangle=\langle[z],\kappa\rangle\langle[x],\kappa\rangle.
$$
The pairing is `singularPairing`. The product in the hypothesis is pointwise on cocycles. Centrality makes the equation compatible with replacing $x$ by a cohomologous cocycle in the elliptic torus.
