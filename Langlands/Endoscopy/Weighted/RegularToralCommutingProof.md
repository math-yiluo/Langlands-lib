# Rational conjugates commuting with a regular toral vector: proof

Module `Langlands.Endoscopy.Weighted.RegularToralCommutingProof` proves
`Langlands.Endoscopy.Weighted.RationalLie.RegularToralCommutingFiniteStatement` (module
`Langlands.Endoscopy.Weighted.RegularToralCommuting`) as the theorem
`Langlands.Endoscopy.Weighted.RationalLie.regularToralCommutingFinite`. The auxiliary
lemmas are in the namespace `Langlands.Endoscopy.Weighted.RegularToralCommutingProof`.

The proof follows the route sketched in the statement's page, with one change. Steps 2
and 3 there (the centralizer of $s$ and the scheme-theoretic centralizers) are replaced
by the Bruhat-cell conjugacy argument of `Langlands.Ngo.ChevalleyCell`: two toral vectors
that are conjugate under $G(k)$ have toral coordinates related by a Weyl element. So
the Lean proof needs only the centralizer of $\xi$ in the Lie algebra (step 1) and the
finiteness of the Weyl group (step 4).

Throughout the first part, $k$ is a field, $G$ is an affine group scheme over $k$, and
`p : SplitPinning G` is a split pinning with split maximal torus $T$ (`p.torus`) and
inclusion $T \to G$ (`p.inclusion`). For a tangent vector $\xi$ of $T$ over $k$ and a
character $\chi$ of $T$, $d\chi(\xi)$ denotes the $\varepsilon$-coefficient of the
dual-number value $\chi(\xi) = 1 + \varepsilon\, d\chi(\xi)$
(`Lie.characterValue χ ξ.val`). `toralVector p ξ` is the image of $\xi$ in
$\mathfrak g(k) = \operatorname{Lie}(G)(k)$.

## The centralizer of a regular toral vector

`toral_of_lie_eq_zero` assumes $d\alpha(\xi) \neq 0$ for every root $\alpha$ of the
pinned root datum, and takes $s \in \mathfrak g(k)$ with
$[\mathrm{toralVector}\ p\ \xi, s] = 0$. It concludes that $s = \mathrm{toralVector}\ p\ \zeta$
for some tangent vector $\zeta$ of $T$ over $k$.

Write $A = \operatorname{ad}(\mathrm{toralVector}\ p\ \xi)$ and $W_\chi$ for the weight
spaces of $T$ on $\mathfrak g(k)$ (`weightSpace p.inclusion`).

1. By `GeometricLie.toral_bracket`, $A$ acts on $W_\chi$ as multiplication by
   $d\chi(\xi)$.
2. `isInternal_weightSpace_of_isSplitTorus` says that $\mathfrak g(k)$ is the internal
   direct sum of the $W_\chi$. A nonzero character with $W_\chi \neq 0$ lies in
   `roots p.inclusion`, which is the range of the roots of the pinned root datum
   (`p.isRootDatum.2.1`). Hence $\mathfrak g(k) = W_0 + V$, where $V$ is the sum of the
   root spaces $W_\alpha$.
3. By step 1 and the hypothesis $d\alpha(\xi) \neq 0$, $A$ maps $V$ into $V$ and onto
   $V$: each $w \in W_\alpha$ is $A(d\alpha(\xi)^{-1} w)$. The group $G$ is smooth, being
   connected reductive, so $\mathfrak g(k)$ is finite-dimensional
   (`Lie.finite_lieKernel_of_smooth`). The restriction of $A$ to $V$ is a surjective
   endomorphism of a finite-dimensional space, hence injective
   (`LinearMap.injective_iff_surjective`).
4. Write $s = s_0 + v$ with $s_0 \in W_0$ and $v \in V$. The zero character has
   $d0(\xi) = 0$ (`Lie.characterValue_zero`), so $A s_0 = 0$. Then $A v = A s = 0$, and
   injectivity on $V$ gives $v = 0$. Thus $s \in W_0$.
5. The maximal torus $T$ is its own scheme-theoretic centralizer
   (`maximalTorusCentralizer`). `Lie.zeroWeightMap_surjective_of_selfCentralizing` then
   says that every element of $W_0$ is the image of a tangent vector of $T$. This gives
   $\zeta$ with $s = \mathrm{toralVector}\ p\ \zeta$.

## Conjugate toral vectors and the Weyl group

The private lemmas `normalizer_weyl` and `equal_of_intertwining` restate the private
lemmas of the same names in `Langlands.Ngo.ChevalleyConjugacy`, and have the same
proofs.

- `normalizer_weyl`: a rational point $n$ of the normalizer of $T$ acts on the
  characters of $T$ through an element $w$ of the Weyl group of the pinned root datum.
  The proof uses the description of the Weyl image in `weylGroup`.
- `equal_of_intertwining`: suppose a point $g$ of $G$ over a $k$-algebra $A$
  intertwines no two distinct points of $T$ over test schemes, and suppose
  $\operatorname{Ad}(g)$ carries $\mathrm{toralVector}\ p\ \xi$ to
  $\mathrm{toralVector}\ p\ \zeta$. Then $\xi = \zeta$. The adjoint action on the tangent
  vector is conjugation of dual-number points, so the hypothesis applies to the two
  dual-number points $\xi$ and $\zeta$.

`weyl_of_conjugate` takes $g \in G(k)$ with
$\operatorname{Ad}(g)(\mathrm{toralVector}\ p\ \xi) = \mathrm{toralVector}\ p\ \zeta$,
together with $k$-algebra maps $x, y$ from the toral algebra to $k$ satisfying
`IsToralTangent ξ x` and `IsToralTangent ζ y`. It finds a Weyl element $w$ with
$x = y \circ \mathrm{toralAction}\ w$.

- `cell_intertwining`, applied to the local ring $k$, gives a rational normalizer point
  $n$ such that $n^{-1} g$ intertwines no two distinct points of $T$.
- `normalizer_weyl` gives the Weyl element $w$ of $n$.
- `normalizer_action` gives a tangent vector $\zeta'$ with
  $\operatorname{Ad}(n^{-1})(\mathrm{toralVector}\ p\ \zeta) = \mathrm{toralVector}\ p\ \zeta'$
  and `IsToralTangent ζ' (y.comp (toralAction k p.rootDatum w))`.
- Then $\operatorname{Ad}(n^{-1} g)$ carries $\mathrm{toralVector}\ p\ \xi$ to
  $\mathrm{toralVector}\ p\ \zeta'$, and `equal_of_intertwining` for $n^{-1} g$ gives
  $\xi = \zeta'$. Uniqueness of toral coordinates
  (`IsToralTangent.unique`) then gives $x = y \circ \mathrm{toralAction}\ w$.

`finite_toral_conjugates` shows that only finitely many tangent vectors $\zeta$ have
$\mathrm{toralVector}\ p\ \zeta$ conjugate under $G(k)$ to $\mathrm{toralVector}\ p\ \xi$.
The split torus theorem `toralTangent` gives a bijection $e_k$ from tangent vectors of
$T$ over $k$ to $k$-algebra maps from the toral algebra, with
`IsToralTangent ζ (e_k ζ)`. By `weyl_of_conjugate`, the image under $e_k$ of the set lies
in the range of $w \mapsto e_k(\xi) \circ \mathrm{toralAction}\ w^{-1}$. The Weyl group is
finite (`finite_weylGroup`), and $e_k$ is injective.

## The rational statement

`regularToralCommutingFinite` fixes $x \in \mathfrak g(F)$ with
`RationalLie.IsRegularToral G x`. Let $E$ be `Lie.kernelBaseChangeLieEquiv F K G`, which
identifies the Lie algebra of $G_K$ over $K$ with the $K$-points of the Lie algebra of
$G$; its underlying linear map is `Lie.kernelBaseChangeLinearEquiv F K G K`. Let
$s \mapsto s_K$ be `lieKernelMapLinear G (Algebra.ofId F K)`. The predicate supplies a
field $K$ with an $F$-algebra structure, a split pinning $p$ of $G_K$, a tangent vector
$\xi$ of its torus over $K$ with $d\alpha(\xi) \neq 0$ for all roots, and
$g \in G(K)$ with $\operatorname{Ad}(g)(x_K) = E(\mathrm{toralVector}\ p\ \xi)$.

Define
$$\Phi(s) = E^{-1}\bigl(\operatorname{Ad}(g)(s_K)\bigr).$$

- $\Phi$ is injective, since $s \mapsto s_K$ is injective
  (`Lie.lieKernelMapLinear_base_injective`) and $\operatorname{Ad}(g)$ and $E$ are
  invertible.
- $\Phi$ preserves brackets, by `Lie.lieKernelMapLinear_lie`, `Lie.adjoint_lie` and
  `LieEquiv.map_lie`, and $\Phi(0) = 0$.
- $\Phi(x) = \mathrm{toralVector}\ p\ \xi$, by the choice of $g$.
- For $s = \operatorname{Ad}(h)x$ with $h \in G(F)$, let $h'$ be the image of $h$ in
  $G(K)$, and let $m \in G_K(K)$ correspond to $g h' g^{-1}$ under
  `Lie.affineBaseChangeEquiv F K G K`. Then
  $\Phi(s) = \operatorname{Ad}(m)(\mathrm{toralVector}\ p\ \xi)$. This uses
  `Lie.kernelBaseChangeLinearEquiv_adjoint` (compatibility of $E$ with the adjoint
  actions) and `adjoint_naturality` (compatibility of $s \mapsto s_K$ with the adjoint
  actions).

Now let $s$ be in the orbit with $[s, x] = 0$. Then
$[\mathrm{toralVector}\ p\ \xi, \Phi(s)] = -\Phi([s, x]) = 0$. So
`toral_of_lie_eq_zero` gives $\zeta$ with $\Phi(s) = \mathrm{toralVector}\ p\ \zeta$,
and by the previous item this $\zeta$ lies in the finite set of
`finite_toral_conjugates` for $\xi$ (over the field $K$). The image under $\Phi$ of the
set in the statement therefore lies in the image of a finite set under
`toralVector p`. Since $\Phi$ is injective, the set is finite
(`Set.Finite.of_finite_image`).

No hypothesis on the characteristic is used.
