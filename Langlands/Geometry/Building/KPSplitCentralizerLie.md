# Character bounds for the Lie filtration of a split centralizer

Let $F$ be a nonarchimedean local field. The linear map
`toralLieCoordinates A T` evaluates the differentials of the rational
characters of $T$ on `GenericLie A T.toGrp`. It is `ToralCoordinates.toralCoord`
composed with `GenericLie.equiv`. In particular its value at $X$ and $\chi$
is the coefficient of $\varepsilon$ in the character value on the
corresponding dual-number point. The parameter $A$ selects the type of the
generic Lie algebra. The map is linear over the field.

## The split torus calculation

Write $K$ for the maximal unramified extension and $\Omega$ for the separable
closure of $F$. Use the additive valuation on $\Omega$ normalized over $F$.
The following argument derives a character test from the induced-torus
filtration and the integral model description of the toral lattice.

1. `characterValue_snd_kernelFieldExtension` shows that extending a tangent
   vector and a character extends the differential value by the field map.
   The proof identifies the extended tangent after `kernelBaseChangeEquiv`
   and uses compatibility of character evaluation with change of coefficients.
2. For a split torus over $K$ and positive depth $s$, the torus is induced,
   so `tangentCharacter_depth_of_mem_minimalCongruentLie` gives the valuation
   bound $v(d\chi(X))\ge s$. Conversely, every geometric character descends
   since the torus is split. The bounds give `TorusMoyPrasadCharacterRelation`
   at the identity for $X$. Zero has the same relation. The difference lemma
   `sub_mem_minimalCongruentLie_of_induced_characterRelation` gives membership
   for $X-0$.
3. `mem_minimalCongruentLie_split` applies this equivalence at $s+1$ to
   $\pi X$, for every $s\ge 0$. By `minimalCongruentLieFiltration` the
   lattice at $s+1$ is the lattice at $s$ multiplied by the maximal ideal.
   The image of the base uniformizer $\pi$ generates that ideal. Cancelling
   it in the vector space and subtracting its valuation from the bounds
   proves the equivalence also at depth zero.
4. `mem_minimalCongruentBaseLie_split` takes the inverse image over $F$.
   Again all characters descend. Compatibility of the normalized valuation
   with field embeddings gives the bounds over $F$ itself.

## The centralizer in the ambient group

Suppose a maximal torus inclusion $i:T\to G$ agrees, via a torus
isomorphism, with the apartment torus of `P`. This makes the apartment
torus maximal, so it represents its own centralizer by
`maximalTorusCentralizer`. The comparison isomorphism to the chosen
centralizer identifies the respective character lattices by pullback.
The differential of the centralizer inclusion is injective, and
`centralizerModelLie_eq_baseLie` identifies its model lattice with the
descended toral lattice above. This proves `mem_centralizerLieImage_of_split`
for the data constructed by `lieFiltrationData`.

For `mem_centralizerLieImage_adjoint_iff`, suppose instead that conjugation
by $g$ carries $i$ to the apartment torus via the given isomorphism. Write
$n=\lceil-r\rceil_+$ and choose an integral $\pi$ of valuation one. Then

$$
 \pi^n\operatorname{Ad}(g)\,di(X)\in\operatorname{centralizerLieImage}(r+n)
 \quad\Longleftrightarrow\quad
 \forall\chi,\quad r\le v_F(d\chi(X)).
$$

The adjoint action is the differential of the inner automorphism. Apply
the preceding result to the conjugated inclusion and $\pi^n X$ and cancel
$n$ from both sides of each valuation bound. This is the toral term of the
real-depth test in `LieFiltrationData.mem_lieFiltrationReal_iff_components`.
