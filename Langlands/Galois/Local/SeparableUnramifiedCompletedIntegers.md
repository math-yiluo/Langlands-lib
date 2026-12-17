# Two constructions of the completed unramified integers

Let \(F\) be a nonarchimedean local field and \(E\) the inertia fixed field in the separable closure. Put \(L=\widehat E\) for the normed completion. The scoped instance `completedHasExtension` compares the canonical valuations, so that the standard map from \(\mathcal O_F\) to \(\mathcal O_L\) is available. The map `fixedIntegerToField` sends an element of \(\mathcal O_E\) to its image under the dense embedding \(E\to L\).

`CompletedIntegersStatement` states that there exists an \(\mathcal O_F\)-algebra isomorphism
\[
  \widehat{\mathcal O_E}\ \simeq\ \mathcal O_L
\]
where the left side is the completion for the maximal ideal. After inclusion into \(L\), this isomorphism agrees on \(\mathcal O_E\) with `fixedIntegerToField`. It intertwines the adic and metric extensions of every \(F\)-automorphism of \(E\). Agreement on \(\mathcal O_E\) alone determines it among such algebra isomorphisms.

This is an auxiliary comparison for the integral subgroups in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.2.1 and Proposition 8.2.5, printed pp. 143–144. The two presentations arise from taking points of the integral model over a complete local ring and taking integral points inside the group over the completed field. Equivariance allows comparison of their Frobenius actions.
