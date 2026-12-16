# Realizing rational character maps on tori

The paragraph before Theorem 1.12.7 in [Ngô, *Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7), p. 25, passes from the split tori to the tori of matching regular centralizers. [Halleck-Dubé, *The weighted fundamental lemma for non-split groups*](https://arxiv.org/abs/2611.26750v1), Remark 17.7, p. 173, uses the resulting local identification to compare measures. The two statements here isolate the passage from a rational map of lattices to morphisms over a field. They make the integral multiples explicit.

## Coordinates and compatibility

Let $T,U$ be tori over a field $F$. Write $X^*(T)$ for `geometricCharacters T`, the character lattice over a separable closure of $F$. Fix integral coordinates
$$
 e:X_A\simeq X^*(T),\qquad d:X_B\simeq X^*(U).
$$
For a Galois element $\sigma$, `latticeAction e σ` is $e^{-1}\sigma e$ with the canonical Galois action on characters. Given `ψ : Isogeny A B`, `CompatibleTori ψ e d` requires $\psi^*:X_{B,\mathbf Q}\to X_{A,\mathbf Q}$ to intertwine these actions after rationalization. This is a condition on the tori in their chosen coordinates. In the regular centralizer application one must identify those actions geometrically.

For a rational equivalence $\phi$ in the direction of $\psi^*$ and a morphism $f:T\to U$, `RepresentsMultiple e d φ n f` means
$$
 e^{-1}f^*d(y)=n\phi(y)\quad\text{in } X_{A,\mathbf Q}\quad(y\in X_B).
$$
Here $f^*$ is computed by base change of the actual morphism to the separable closure followed by character pullback.

## Two directions and a common multiple

`TorusRealizationStatement` assumes `CompatibleTori` and a [good prime](CharacterLattices.md) $p$ for $\psi$. It asserts that for some $n$ coprime to $p$ there are morphisms $f:T\to U$ and $g:U\to T$ representing $n\psi^*$ and $n(\psi^*)^{-1}$, respectively. Both composites equal multiplication by $n^2$ on their respective tori, expressed by the natural-number multiples of the identity in the category of commutative group schemes. This power is the one relevant to the compact open comparison when $p$ is the residue characteristic.

The reason is that clearing both denominators by the same $n$ gives integral maps. They intertwine Galois actions since the lattices embed in their rationalizations. The [absolute character anti-equivalence](../../GroupScheme/Torus/AbsoluteCharacterEquivalenceStatement.md) allows the maps to descend to the field, and their composites can be checked on characters.

`TorusMultipleStatement` says that if $f,g:T\to U$ represent $m\psi^*,n\psi^*$, then $nf=mg$. Indeed both sides pull back characters by the same map in rational coordinates. This equality does not require a prime condition. It supplies the common multiple for comparing two choices of denominator.
