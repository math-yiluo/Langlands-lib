# Proof of the canonical L-embedding statement

This module proves `Langlands.Endoscopy.Cover.CanonicalEmbeddingStatement`, stated in
`Langlands.Endoscopy.Cover.CanonicalEmbedding` after Kaletha, *On L-embeddings and double covers
of tori over local fields*, §4.1. The theorem is

```lean
theorem Langlands.Endoscopy.Cover.canonicalEmbedding : CanonicalEmbeddingStatement
```

For a pinned realization $(b, j, x, s)$ of the dual group of a connected reductive group with a
maximal torus split over a finite Galois extension $K/F$, and a Tits system `C` for the cover
datum of the roots, the statement asks for four things (`CanonicalEmbeddingLaw`):

1. there is exactly one base gauge for $b$;
2. for a base gauge $p$, there is exactly one canonical embedding
   $\eta : {}^L S_p \to {}^L G$ of the Weil pullback of the cocycle of $p$;
3. every parameter lift has exactly one parameter twist;
4. change of pinning: if $(b', j', x', s')$ is a second pinned realization related to the first
   by $(g, \mu)$ (`RelatedPinnings`), with base gauge $r$ and canonical embedding $\eta'$, then
   some $h$ in the dual group conjugates $\eta$ into $\eta'$ after the gauge change from $p$ to
   $r$:
   $\eta'(z \cdot c_{p,r}(q(w)), w) = h\, \eta(z, w)\, h^{-1}$.

## Assembly

`canonicalEmbedding` derives the closed-immersion hypothesis on the base-changed torus
embedding from the maximality of the torus, and then takes

- clause 1 from `existsUnique_isBaseGauge`;
- clause 2 from `existsUnique_canonicalEmbedding` of
  `Langlands.Endoscopy.Cover.CanonicalEmbeddingConstruction`, whose product-law hypothesis
  `PinnedProductLaw` is supplied by `Langlands.Endoscopy.Cover.pinnedTitsProduct`
  (module `Langlands.Endoscopy.Cover.PinnedTitsProductProof`) applied to the same realization;
- clause 3 from `existsUnique_parameterTwist`;
- clause 4 from `pinningChange` below.

## Change of pinning, in a twisted pinning (section `Twist`)

Here the ambient group is a subgroup `grp` of `ComplexGL n × W`, the root pairing is
`P : RootPairing ι ℤ X Y`, and a twisted pinning is the structure
`TransferFactor.DualTits.TwistData grp P b ρY δ q j x s` of
`Langlands.Endoscopy.TransferFactor.DualTitsTwist`: a dual splitting with simple Tits elements,
a lift `δ` of the Galois action to automorphisms of `P`, and for each $w$ a Weyl element
$\omega_w$ (`omega`) with $s(w)$ acting on the dual torus as
$g_w = \omega_w^{-1}\,\delta(q(w))$ (`aut`). The dual Tits representative of a Weyl element
$v$ is `DualTits.tits H.lifts v`, written $n(v)$ below.

- `titsSign_eq_titsSigns`: the sign `DualTits.titsSign b v w` of the Tits product law
  $n(v)\,n(w) = j(\text{sign})\,n(vw)$ (`DualTits.tits_mul_tits`) is the sign
  `titsSigns P b.IsPos v w` of `Langlands.Endoscopy.Cover.CanonicalEmbeddingSigns`; both are the
  product of $(-1)^{\beta^\vee}$ over the same set of roots, and the proof unfolds both.
- `twist_aut_mul_eq`: if $j' = \operatorname{Int}(g) \circ j \circ \widehat\mu$ and
  $s' = \operatorname{Int}(g) \circ s$, then $g_w\,\mu = \mu\,g'_w$ as automorphisms of `P`.
  Both sides act in the same way on the dual torus, by conjugating the identity
  $s'(w)\,j'(t)\,s'(w)^{-1} = j'(g'_w t)$ by $g^{-1}$; `autDual_injective` and the injectivity of
  $j$ conclude.
- `twist_conj`: if $(g, \mu)$ carries $(b, j, x)$ to $(b', j', x')$ (`IsPinningTransport`) and
  $s' = \operatorname{Int}(g) \circ s$, then with
  $h = g\, n(\mu)\, j(u_\mu)$, where $u_\mu$ = `negSigns P b.IsPos μ` is the product of
  $(-1)^{\beta^\vee}$ over the positive roots $\beta$ that $\mu$ makes negative,
  $$j'(z\,c_w)\; n'(\omega'_w)\; s'(w) = h\,\bigl(j(z)\, n(\omega_w)\, s(w)\bigr)\,h^{-1},$$
  where $c_w$ = `gaugeSigns P b.IsPos (b.IsPos ∘ μ) (δ (q w))`. The proof:
  - transports the Tits element of $\omega'_w$ for the second pinning back to the first one by
    `isDualTitsElement_conj` for the inverse transport, so that
    $n'(\omega'_w) = g\, n(\mu\,\omega'_w\,\mu^{-1})\, g^{-1}$;
  - computes from `twist_aut_mul_eq` that
    $\mu\,\omega'_w\,\mu^{-1} = \mu\,\delta(q(w))\,\mu^{-1}\,g_w^{-1}$ and that
    $\mu\,\omega'_w\,\mu^{-1}$ times the Weyl element $g_w \mu g_w^{-1}$
    (`RootBase.weylConj`) equals $\mu\,\omega_w$;
  - applies `conj_eq_of_titsSigns` of `Langlands.Endoscopy.Cover.CanonicalEmbeddingPinningChange`
    with the torus actions given by `DualTits.tits_conj` and `TwistData.conj_section`, the
    conjugate $s(w)\,n(\mu)\,s(w)^{-1} = n(g_w \mu g_w^{-1})$ (`TwistData.section_tits`), the
    two Tits product laws $n(\mu)\,n(\omega_w)$ and
    $n(\mu\omega'_w\mu^{-1})\,n(g_w\mu g_w^{-1})$ from `DualTits.tits_mul_tits`, and the
    preservation of positivity by $g_w$ (`TwistData.isPos_aut_iff`). That lemma rests on the
    sign identity `autDual_gauge_mul_eq_titsSigns`.

## Change of pinning, for the split pairing (section `Change`)

Here `P : SplitPairing F K T I` is the split root pairing of a maximal torus `T` of `G`.

- `isPos_transport`: if $a$ is simple for $b'$ exactly when $\mu a$ is simple for $b$, then a
  root $\beta$ is positive for $b'$ exactly when $\mu\beta$ is positive for $b$; via
  `basePositive_root_iff` it is `basePositive_transport`.
- `isPos_negIdx`: a root is positive exactly when its negative is not (`basePositive_neg_iff`).
- `character_gaugeChange`: for base gauges $p$ of $b$ and $r$ of $b'$, where $b'$ has the
  positivity of $b$ transported by $\mu$, the character of the gauge change
  `(CoverDatum.ofRoots hG hi hT).gaugeChange p r σ` is
  `gaugeSigns P b.IsPos (b.IsPos ∘ μ)` at the automorphism of `P` induced by $\sigma$. Both are
  products over the roots of the same signs: the products are matched along the bijection
  `hP.rootIndex`, with the Galois action on root indices given by `ofRoots_act_rootIndex` and the
  sign of a root identified through `hP`.
- `pinningChange`: clause 4 of the statement. Both pinned realizations give twisted pinnings
  (`TwistData`) with `δ` the Galois action on the root datum; the representatives $a(w)$ of the
  canonical embeddings are the dual Tits representatives $n(\omega_w)$
  (`TwistData.eq_of_isGaloisWeylTwist`). The element $h = g\, n(\mu)\, j(u_\mu)$ lies in the
  dual group, and the identity of `twist_conj`, combined with `character_gaugeChange`, is the
  required conjugacy on the $\operatorname{GL}_n$ component; on the $W$ component both sides
  are $w$.

The route is that of Kaletha §4.1 for the change of pinning by an inner automorphism; the
relabelling of the base by the Weyl element $\mu$ allowed by `RelatedPinnings` is handled by
the Tits product law and the sign identity of `CanonicalEmbeddingSigns`.
