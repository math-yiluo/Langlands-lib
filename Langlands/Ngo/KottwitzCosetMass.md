# Kottwitz coordinates for the completed Lie coset count

`Langlands.Ngo.KottwitzCosetMassStatement` refines the local counting step of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.2.5, by retaining the component formula needed to interpret the weight in §8.2.7. This is an internal formulation using complex characters.

Let $F$ be a nonarchimedean local field, $K$ its separable closure, $I$ inertia and $L$ the completion of its maximal unramified extension. Fix a geometric Frobenius lift acting on $L$ by $\rho$ and preserving its valuation ring in both directions. Let the centralizer of the given reductive Lie orbit be an affine torus $J$ locally of finite type, with a smooth integral model $M$ having geometrically connected fibres. The ambient integral model is smooth with connected special fibre. Suppose the actual integral Lie cosets have a `CosetFibre` $A$ for $M$ and $\rho$ with finite twisted groupoid.

`CosetFibre.withCoordinates` changes only the isomorphism from the twist coinvariants to the Galois coinvariants of the cocharacter lattice $Y$ of $J$. In particular the action, permutation, objects and arrows are unchanged. The statement supplies coordinates satisfying `HasKottwitzCoordinates`. The Picard quotient projects to the quotient for the neutral component of a bounded torus model, which is identified with $Y_I$. This map is required to satisfy the Kottwitz formula on unramified points extended to $L$ via `IsCompletedPointMap`. If a Picard point maps to the inertia class of $x\in Y$, its twist has coordinate the Galois class of $x$.

For every identification of the orbit's separable closure with $K$, there is an isomorphism of torus cohomology groups carrying cocycles by that identification. For every centralizer Haar measure $dt$ the same finite groupoid then satisfies

$$\#_{\rm st}=\operatorname{vol}_{dt}(M(\mathcal O_F))\,SO,\qquad
\#_{\xi^{-1}}=\operatorname{vol}_{dt}(M(\mathcal O_F))\,O^\chi.$$

Here $SO$ and $O^\chi$ use the integral Lie test. The second identity uses the supplied coordinates and applies when $\chi$ is the evaluation cup character of the transported dual parameter $\xi$ under that cohomology isomorphism. The inverse on the count side accounts for geometric Frobenius.
