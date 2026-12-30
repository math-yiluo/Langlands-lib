# Affine coordinates for a prescribed linear jet

In Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.6.6, the restriction to a fixed truncated disc gives linear conditions on sections. The following argument isolates the linear algebra and the passage to finite fields in this step of §8.8.7. The interpretation of the linear map as jet restriction, its surjectivity, and the existence of an allowed geometric vector are inputs in applications.

`LinearJetFiber` fixes a finite dimensional vector space $V$ over a field $k$, a surjective linear map $e:V\to W$, and a prescribed value $w$. Choose $v_0$ with $e(v_0)=w$ and a basis $(b_i)$ of the kernel. Over a commutative $k$-algebra $E$, `parametrize` sends a tuple $x$ to

$$1\otimes v_0+\sum_i x_i(1\otimes b_i).$$

`prescribed`, `injective` and `range_parametrize` show that this parametrizes precisely the vectors with image $1\otimes w$. Flatness over the field preserves the injection of the kernel and identifies its image after scalar extension with the kernel of the extended map.

Using a basis of $V$, `coordinate` gives the affine polynomials of this parametrization over $k$. `coordinate_eval` proves the evaluation formula, and `map_apply` expresses it on spectra. Conversely `map_fieldPoint` recovers a vector with the prescribed image from any field point of the parameter space, using the equivalence between affine scheme maps and algebra homomorphisms.

Let $O$ be an open of the ambient affine space. `Meets` requires a solution in $O$ over an algebraically closed extension. `preimage_nonempty` applies the range calculation to this solution, yielding a point in the inverse image of $O$. Given a comparison map on $O$, `onOpen` restricts it to this [open of the parameter space](OpenParameter.md), and `onOpen_vector` recovers the prescribed vector there. Finally, `vectors_large` uses the map to the ground field spectrum to deduce that a solution in $O$ exists over every sufficiently large finite extension of a finite $k$. The prescribed value is extended from $k$ throughout.
