# Geometric conjugation of tori and conjugation in the dual group

`embed_compare` proves the comparison clause of `Elliptic.DualModel` for the embeddings of
`Embeddings`. For choices $a,b$ and an isomorphism $e:T_{a,\bar F}\to T_{b,\bar F}$,
$$\bigl(\exists g:\ a.\mathtt{IsConjugationComparison}\ \bar F\ b\ g\ e\bigr)\iff
\exists x\in\widehat G\ \forall z:\ x\,j_b(z)\,x^{-1}=j_a(\mathtt{dualPullback}\ e\ z).$$
Both sides are reduced to the same condition on a Weyl element of the base datum.

## Two general lemmas

- `weightMap_iff_coweightMap`: let $e$ be an equivalence between root data whose pairings are
  the lattice pairings of tori $T,T'$, and let $\varphi:T\to T'$ be an isomorphism. Then the
  weight map of $e$ is $\chi\mapsto\chi\circ\varphi^{-1}$ iff its coweight map is
  $\nu\mapsto\varphi^{-1}\circ\nu$. The two maps are transpose for the perfect pairings
  (`RootPairing.Hom.weight_coweight_transpose_apply`, `latticePairing_precomp`).
- `exists_normalizing_iff`: for a split pinning and an automorphism $\psi$ of its torus,
  $\psi$ is induced by a normalizing point (`IsNormalizingPoint`) iff some Weyl element acts
  on characters by $\chi\mapsto\chi\circ\psi^{-1}$. One direction is
  `StarActionIndependence.exists_weyl_of_isNormalizingPoint`. For the other, the Weyl group
  statement `weylGroup` identifies the image of the normalizer (`weylImage`) with the Weyl
  group. The torus automorphism of a normalizing point is determined by its action on
  characters (`IsSplitTorus.hom_ext_of_characters`).

## The geometric side

`transport_comparison` reads the transport of $a$ as a conjugation comparison from $a_0$ to
$a$, and `transport_coweight` computes its coweight map as $\nu\mapsto\varphi_a^{-1}\circ\nu$.
Put $\psi$ = `baseAut` $=\varphi_a^{-1}\circ e^{-1}\circ\varphi_b$, an automorphism of
$T_{a_0,\bar F}$. Composing conjugation comparisons (`IsConjugationComparison.trans` and
`.symm`) gives `exists_comparison_iff`: a conjugator from $a$ to $b$ through $e$ exists iff a
point normalizes $T_{a_0,\bar F}$ through $\psi$. With the two lemmas this becomes
`exists_comparison_iff_weyl`: some Weyl element $w$ of the base datum has coweight map
$\nu\mapsto\psi^{-1}\circ\nu$.

## The dual side

`compareLattice` is the automorphism $f=e_b^\vee\circ e_*\circ(e_a^\vee)^{-1}$ of $Y$. By
`dualTransport_dualPullback` the dual pullback along $e$ becomes precomposition with $f$ on
$\operatorname{Hom}(Y,\mathbb C^\times)$. So the right side says that some element of the
dual group conjugates $\rho(\kappa)$ to $\rho(\kappa\circ f)$ (`embed_conj_iff`, written with
`baseEmbed`). By `exists_conj_iff_weyl` this holds iff some Weyl element has coweight map $f$
(`baseEmbed_conj_iff_weyl`). Finally `compareLattice_apply` computes
$f(\nu)=\varphi_b^{-1}\circ e\circ\varphi_a\circ\nu=\psi^{-1}\circ\nu$, so the two Weyl
conditions coincide.
