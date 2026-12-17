# Proof of the reduction of the realization of normalizer cocycles

`normalizerCocycleRealizationReduction` proves
[`NormalizerCocycleRealizationReductionStatement`](NormalizerCocycleRealizationReduction.md):
`PreimageTorusCentralizerStatement` implies
`NormalizerCocycleRealizationStatement`. It follows the argument on the page of
[`NormalizerCocycleRealizationStatement`](NormalizerCocycleRealization.md).

Notation: $F$ is a nonarchimedean local field, $K$ its separable closure,
$G$ connected reductive over $F$, `a` a `Choice F G` with maximal torus $T$
(`a.inclusion`), simply connected cover $G_{\mathrm{sc}}$ (`a.cover`), the
composite $p:G_{\mathrm{sc}}\to G$ (`a.covering ≫ a.derivedInclusion`) and
inverse image torus $U$ (`a.scTorus`). The cocycle is
$n:\Gamma\to G_{\mathrm{sc}}(K)$, with $n(\sigma)$ normalizing $U_K$ through
$\theta_\sigma$. For a $K$-point $h$, $\operatorname{int}(h)$ is
`innerIso h`, $t\mapsto hth^{-1}$; $\sigma(h)$ is `rationalConjugate F K _ σ h`.

## Steps of the main proof

1. **Trivializing the cocycle** (`exists_rationalConjugate_eq_mul`). The
   cocycle is moved to the coefficient points of $G_{\mathrm{sc}}$ along  `baseChangeCoeffEquiv`, which intertwines `rationalConjugate` with
   `GaloisPoint.conjugate`. The vanishing theorem `simplyConnectedH1`
   for simply connected groups over nonarchimedean local fields makes its class
   trivial, which gives $g\in G_{\mathrm{sc}}(K)$ with
   $\sigma(g)=g\,n(\sigma)$ for all $\sigma$.
2. **The image point.** Let $x=p(g)\in G(K)$. `rationalConjugate_comp_eq_mul`
   gives $\sigma(x)=x\,p(n(\sigma))$.
3. **Galois stability of the conjugate torus.** The homomorphism
   $T_K\to G_K$, $i_K\gg\operatorname{int}(x)$, has Galois-invariant range:
   - `range_inclusion_comp_innerIso_eq`: conjugation by $p(n(\sigma))$
     preserves the range of $i_K$. Here $n(\sigma)$ normalizes $U_K$, hence
     $p(n(\sigma))$ normalizes the image of $U_K$ in $G_K$
     (`IsNormalizingPoint.comp_hom`), and so it normalizes the centralizer of
     that image (`range_comp_innerIso_eq_of_normalizing`). By the hypothesis
     `PreimageTorusCentralizerStatement`, transported to $K$ by
     `torusCentralizer_baseChange` and `SubgroupFunctor.range_baseChangeHom`,
     this centralizer is the range of $i_K$.
   - `range_radicalGaloisHom_comp_innerIso_eq`: the Galois translate
     (`radicalGaloisHom`) of $i_K\gg\operatorname{int}(x)$ is, up to the descent
     isomorphism, $i_K\gg\operatorname{int}(\sigma(x))$
     (`radicalGaloisHom_comp_innerIso`); since
     $\operatorname{int}(\sigma(x))=\operatorname{int}(p(n(\sigma)))\gg\operatorname{int}(x)$
     (`innerIso_mul_hom`), the previous item gives equality of ranges.
4. **Descent.** $i_K\gg\operatorname{int}(x)$ is a maximal torus of $G_K$
   (`maximalTorusBaseChange`, then composition with an
   isomorphism). `Descent.GaloisInvariantClosedSubgroup.overlap_range_eq`
   turns Galois invariance of its range into the overlap condition of
   `IsMaximalTorus.exists_descent_of_overlap_range_eq`, which yields a maximal
   torus $j:T_0\to G$ over $F$ and an isomorphism
   $e:(T_0)_K\cong T_K$ with $j_K=e\gg i_K\gg\operatorname{int}(x)$.
   The new choice is `b := { a with torus := T₀, inclusion := j, isMaximal := hj }`;
   its derived subgroup and cover are those of `a`.
5. **Conjugating the preimage tori** (`exists_scTorus_iso`). The preimage tori
   of `a` and `b` over $K$ are `subgroupIntersection`s (pullbacks)
   of $p_K$ with $i_K$ and with $j_K$, compared with the base changes of the
   pullbacks over $F$ by `subgroupIntersectionBaseChangeIso`. The map
   `pullback.map` with components $\operatorname{int}(g)$, $e^{-1}$ and
   $\operatorname{int}(x)$ is an isomorphism $e_U:U_K\cong U'_K$ satisfying
   `IsConjugatingPoint`: $\iota_K\gg\operatorname{int}(g)=e_U\gg\iota'_K$, for
   the inclusions $\iota,\iota'$ of the preimage tori.
6. **Galois compatibility** (`descent_scTorus_iso_eq`). The Galois translate of
   $e_U$ (conjugated by the descent isomorphisms of $U$ and $U'$) is
   $\theta_\sigma\gg e_U$. Both sides conjugate $\iota_K$ into $\iota'_K$ by
   the same point: the translate by $\sigma(g)$, by
   `IsConjugatingPoint.baseChange_descent_of_eq` together with
   `rationalConjugate_eq_baseChange_descent`, and $\theta_\sigma\gg e_U$ by
   $g\,n(\sigma)$, by `IsConjugatingPoint.mul`. As $\sigma(g)=g\,n(\sigma)$
   and $\iota'_K$ is a closed subgroup, hence a monomorphism, the two
   isomorphisms agree (`eq_of_comp_eq_of_isClosedSubgroup`).
7. **The lattice isomorphism.** $e:X_*(U_K)\to X_*(U'_K)$ is
   $\nu\mapsto\nu\gg e_U$. `galoisRepresentation_comp_hom` identifies the
   Galois translate of $\nu\gg e_U$ with the translate of $\nu$ followed by the
   translate of $e_U$, and step 6 turns the required identity
   $e((\sigma\cdot\nu)\circ\theta_\sigma)=\sigma\cdot e(\nu)$ into
   associativity of composition.

## Auxiliary lemmas

- `range_comp_iso_eq`, `range_comp_innerIso_eq_of_normalizing`: ranges of
  subgroup functors under isomorphisms and normalizing points.
- `baseChange_map_comp_innerIso`, `innerIso_comp_descent`,
  `baseChange_descent_comp_innerIso`, `baseChange_descent_comp_innerIso_of_eq`:
  base change and Galois descent of a conjugate $i\gg\operatorname{int}(h)$.
  The last one names the transported point by an equation; the Galois steps
  use it so that the transported point appears only in the form
  `rationalConjugate F K _ σ h`, which keeps the kernel checks small.
- `rationalConjugate_map_baseChange`, `rationalConjugate_comp_eq_mul`: Galois
  conjugation of $K$-points commutes with base-changed homomorphisms.
- `commIsoOfGrpIso`: an isomorphism of the underlying group schemes of two
  commutative group schemes as an isomorphism of commutative group schemes.
