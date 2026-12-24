# Coroots under the transport data of a realized chart

Module `Langlands.Endoscopy.Weighted.FacetChartCoroots`.

It proves `Langlands.Endoscopy.Weighted.Facet.ChartCorootStatement` (module
`Langlands.Endoscopy.Weighted.FacetChartCorootStatement`) as the theorem
`Langlands.Endoscopy.Weighted.Facet.chartCoroot`, which applies the main theorem
`Langlands.Endoscopy.Weighted.Facet.Chart.Realizes.coroot`.
Let a chart `C : Chart R P` realize a transport table `t : Transport R k`
(`ht : C.Realizes t`). Then for every tame operator `τ`, every root index `a ∈ R`
and every character `χ ∈ D.X`,

`⟨t.weight τ χ, (t.index τ a)^∨⟩ = ⟨χ, a^∨⟩`,

where `⟨·,·⟩` is the root pairing `D.datum.toLinearMap` and `a^∨` is `D.datum.coroot a`.
The weight `t.weight τ` is given only by its action on characters. The theorem says that
its contragredient carries the coroot of `a` to the coroot of `t.index τ a`. This is the
coroot half of the statement that the tame transport acts on the root datum through
automorphisms of the root datum. The root half, `t.weight τ (root a) = root (t.index τ a)`,
is the field `Transport.root` of the transport table itself (module
`Langlands.Endoscopy.Weighted.FacetChart`).

Mathematically, the identity holds because every element `σ` of the Galois group acts on
the root datum of a split maximal torus by an automorphism of the root datum, and the Weyl
group consists of automorphisms of the root datum. The proof below makes this argument
formal for the data of a chart.

Notation: `K = SeparableClosure F`, `Γ = Gal(K/F)`, `T` is the split torus
`C.p.toSplitPinning.torus` of the chart, `ι : T → G_K` is its inclusion, and `g = C.g` is
the conjugator of the chart. `C.point h = g · ι(h) · g⁻¹` is the embedded image of a
geometric torus point `h`. For `σ ∈ Γ`, `inverseConjugate F K C.p.torus σ⁻¹ h` is the Galois
conjugate of `h` in `T(K)`.

## Points of the pinned torus

- `Chart.galois_torusPoint`: `ι` commutes with the Galois action on geometric points,
  `ι(inverseConjugate σ⁻¹ h) = σ • ι(h)`. The proof uses the naturality of points in the
  target ring (`GroupScheme.affinePointsTarget_naturality`) and
  `affineBaseChangeEquiv_inverseConjugate`.
- `Chart.torusPoint_injective`: `ι` is injective on geometric points, since the
  inclusion of a maximal torus is a closed immersion and hence a monomorphism.
- `Chart.basePoints_torus`: the identification `TransferFactor.basePoints` of base points
  over `Spec K` with geometric points is compatible with `ι`.

## A normalizing point from pointwise conjugation

`Chart.mem_normalizerPoints`: let `c ∈ G(K)` be such that both `c` and `c⁻¹` conjugate
`ι(T(K))` into itself. Then the base point corresponding to `c` lies in
`normalizerPoints ι`, so it normalizes the torus on every test scheme. The torus `T` is
split, so it is smooth (`IsSplitTorus.smooth`) and reduced
(`SmoothReducedProof.isReduced_of_smooth_over_field`). Because `K` is separably closed, its
`K`-points are dense (`hasDenseRationalPoints_of_smooth_of_isSepClosed`). The
conjugate of `ι` by the inner automorphism of `c` sends `T(K)` into the range of `ι`.
By `SubgroupFunctor.range_le_of_dense_rationalPoints`, applied with the hypothesis
that `ι` is a closed immersion, its whole range then lies in the range of `ι`. The same
holds for `c⁻¹`.
Then `torusNormalizer_le_normalizerPoints` together with `mem_torusNormalizer` gives the
normalizing point.

`Chart.conj_normalizing`: a normalizing base point `n` with automorphism `σ'` of `T`
(`IsNormalizingPoint`) conjugates `ι(h)` to `ι(σ'(h))` on geometric points. This is
`IsNormalizingPoint.conj_comp` at the test scheme `Spec K`, read through
`TransferFactor.basePoints`.

`Chart.exists_weyl`: every normalizing point acts on the characters of `T` through an
element `w` of the Weyl group `C.p.toSplitPinning.rootDatum.weylGroup`:
`w.weightEquiv χ = (normalizingAut ι n).inv ≫ χ`. This is the first part of
`Langlands.GroupScheme.weylGroup` (the image of the Weyl action of the normalizer is the
Weyl group of the root datum).

## The point `g⁻¹ σ(g)`

- `Chart.Realizes.conj_torusPoint`: for every `σ ∈ Γ` and every geometric torus point
  `h`, `(g⁻¹ σ(g)) · ι(h) · (g⁻¹ σ(g))⁻¹` lies in `ι(T(K))`. Choose a tame operator realized
  by `σ` (`WeightImage.exists_realizedBy`). The torus clause of `C.Realizes` applied to
  the point `inverseConjugate σ h` gives `h'` with `σ • C.point(inverseConjugate σ h) =
  C.point h'`. By `galois_torusPoint` the left side is
  `σ(g) · ι(h) · σ(g)⁻¹`. Conjugating by `g⁻¹` gives the claim.
- `Chart.Realizes.conj_inv_torusPoint`: the same for the inverse. Here
  `(g⁻¹ σ(g))⁻¹ = σ • (g⁻¹ σ⁻¹(g))`, and the previous item for `σ⁻¹` is transported by `σ`
  using `galois_torusPoint`.

## Weights as Galois action followed by a Weyl element

`Chart.Realizes.exists_weyl_weight`: for every tame operator `τ` there are `σ ∈ Γ` and an
element `w` of the Weyl group with

`C.L.weight (t.weight τ ψ) = w.weightEquiv ((C.p.galoisAction σ).weightEquiv (C.L.weight ψ))`

for all `ψ ∈ D.X`, where `C.L` are the Levi coordinates of the chart. Take `σ` realizing
`τ` (`WeightImage.exists_realizer`). By the two previous items and `mem_normalizerPoints`,
`g⁻¹ σ(g)` is a normalizing point `n`. Let `σ'` be its torus automorphism and `w` the
element from `exists_weyl`. The proof shows

`C.L.weight ψ = galoisRepresentation σ⁻¹ (σ'.hom ≫ C.L.weight (t.weight τ ψ))`

by comparing values on all geometric torus points (`Chart.character_ext`). For a torus
point `h`, the torus clause gives `h'` with `σ • C.point h = C.point h'` and
`σ(ψ(h)) = (t.weight τ ψ)(h')`. Using `conj_normalizing`, `galois_torusPoint` and
`torusPoint_injective`, it identifies `h'` with `σ'(inverseConjugate σ⁻¹ h)`. The values
then agree by `characterValue_inverseConjugate`. Finally,
`LeviHeightProof.galoisAction_weightEquiv` expresses
`(C.p.galoisAction σ).weightEquiv` through `galoisRepresentation σ`, and the two Galois
representations cancel.

## The coroot identity

`Chart.Realizes.coroot`. Let `L = C.L`, `g = C.p.galoisAction σ`, and let `w` be as in
`exists_weyl_weight`; both are automorphisms of the root datum of the pinned torus. Put
`i₀ = L.index⁻¹ a` and `j = L.index⁻¹ (t.index τ a)`. Then:

1. `w (g (i₀)) = j` on root indices. Automorphisms of the root datum send roots to roots
   (`RootPairing.Hom.root_weightMap_apply`). By `L.root`, the root of `i₀` is the image of
   `root a`, and `t.root` sends `root a` to `root (t.index τ a)`. Injectivity of the root
   map then gives the equality of indices.
2. The Levi coordinates preserve the pairing with coroots (`L.pairing`). So both sides of
   the claim are pairings in the root datum of the pinned torus: the left side is
   `⟨L.weight (t.weight τ χ), j^∨⟩` and the right side is `⟨L.weight χ, i₀^∨⟩`.
3. Rewrite `L.weight (t.weight τ χ)` as `w (g (L.weight χ))` and `j` as `w (g (i₀))`. Two
   applications of `RootPairing.Equiv.coroot'_weightEquiv` (automorphisms of a root datum
   preserve the pairing of a weight with a coroot) finish the proof.

No structure constants and no pinning compatibility are used: the identity holds for every
chart realizing a transport table.
