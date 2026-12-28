# The integral Kottwitz test on algebraic unramified points

This is an internal reduction for the descent of the inverse dual weight in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.2, Proposition 8.2.7. It combines the coordinate normalization in `KottwitzCosetMass` and the integral character test in `FullPicardWeight` with the presentation in `Counting.UnramifiedPicard`.

Let $J/F$ be a torus and $M$ a smooth integral model with geometrically connected fibres. Put $U=F^{\mathrm{nr}}$ inside the separable closure, $L=\widehat U$ and $Y=X_*(J)$. Let $A$ be a Lie coset fibre with `HasKottwitzCoordinates` for $M$ and an integral-ring-preserving $F$-automorphism of $L$.

`CosetFibre.OnUnramifiedPoints` specifies the coordinate of the twist class of $b\in J(U)$ after extension to $L$ and passage to the local Picard quotient for $M$. If $x\in Y$ represents the Kottwitz invariant of $b$ in inertia coinvariants, the coordinate is the image of $x$ in full Galois coinvariants. The formula quantifies over all lifts and all embeddings giving the specified completion map.

`IntegralKottwitzStatement` asserts that this formula holds for $A$ and determines its coordinate isomorphism uniquely among fibres with the same orbit, model and coefficient operator. For any integral model $N$ whose integral points over $L$ contain those of $M$, it also gives the equivalence

$$
 A.\mathrm{TrivialOnModel}(N,\xi)\quad\Longleftrightarrow\quad
 \xi(x)=1\quad\text{for all }b\in N(\mathcal O_U),\ x\in Y\text{ with }[x]_I=\kappa_J(b).
$$

The right side is `IntegralKottwitzTest`. The loop character on the left evaluates the inverse dual point. Inversion preserves the test for value one. No connectedness of the special fibre of $N$ is required. The equivalence leaves the actual vanishing of the character on these Kottwitz images to be established for the endoscopic data.
