# Exterior generators from a covered geometric fibre

`LocalProductGeneratorsStatement` is a sufficient criterion for the local
action needed in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§§7.6.1–7.6.2, printed pp. 125–126. It develops the suggestion on p. 132
to obtain the fibre freeness of §7.5 from a product formula. It treats a
specific scheme presentation and makes the comparison on complexes explicit.

Let $F=\overline{\mathbf Q}_\ell$. On a scheme $X$ with Noetherian space
take $x\in X$, bounded constructible complexes $H,A$, a morphism
$c:H\otimes A\to A$ and a family of endomorphisms of $A$ commuting with
$c$. Take a pointed map from a strictly henselian local spectrum with
Noetherian space to $(X,x)$, and a map from $\operatorname{Spec} K$
to the local spectrum for an algebraically closed field $K$ of positive
characteristic distinct from $\ell$. Require the two comparisons of fibre
functors at $x$ and at the closed point of the local spectrum.
The pointed map is an open immersion or preserves the perverse heart and
satisfies `PreservesSimpleBoundary`.

Let $G/K$ be a smooth proper geometrically connected commutative group
of dimension $d$. Assume for each ample line bundle on $G$ that the $d$-th
power of its first Chern class is nonzero for some Tate trivialization.
`HasCoveredShear` on the twice pulled back $c$ requires the following data.

* A proper $G$-space $M$ has a `HasTranslationCover` presentation by a
  product, a finite étale Galois quotient with translations on the group
  factor and a finite universal homeomorphism to $M$, with equivariance as
  in `CoveredTraceCaps`.
* A proper product $Z=G\times_K M$ has the projection and action
  coordinates. Its shear cap uses a common Tate comparison as in
  `ProductShear`.
* A morphism $R\Gamma_c(G,F(d)[2d])\to H_K$ and an isomorphism
  $A_K\simeq R\Gamma_c(M,F)$ intertwine the pulled back action with the
  shear cap. Here the subscript $K$ denotes the two successive pullbacks.

Then $V=H^{-1}_c(G,F(d)[2d])$ is finite dimensional of dimension $2d$.
The sum of the ordinary stalk cohomology groups of $A$ at $x$ is finite
dimensional over $F$ and carries a compatible free $\bigwedge_F V$-action.
It has the tensor product retract of `IsCapProduct`. Each generator has a
local lift of degree $-1$ commuting with all the specified endomorphisms
in the sense of `HasEquivariantCaps`.

The criterion uses the smooth trace of §7.4.2 on the fibre, translation
invariance on the group factor and lifting of closed classes over a
strictly henselian base. Constructing the cover, the intertwining
morphisms and the pointed comparisons for a particular family are
separate geometric requirements.
