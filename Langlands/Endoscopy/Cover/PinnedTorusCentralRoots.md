# Central torus points are killed by the simple roots

The module `Langlands.Endoscopy.Cover.PinnedTorusCentralRoots` proves that, for a split pinning
`p` of a group scheme `G` over a separably closed field `k`, a rational point `t` of the torus of
`p` whose image in `G` commutes with every rational point of `G` satisfies `α(t) = 1` for every
simple root `α`. This is the converse of `SplitPinning.commute_of_simpleRoot_characterValues_eq_one`
(module `Langlands.Endoscopy.Cover.PinnedTorusCentral`). Together they show that, over a separably
closed field, the image of a rational torus point commutes with every rational point of `G` exactly
when every simple root takes the value `1` on it. The proof uses the density of the rational points of a smooth scheme over a separably closed field,
so that centrality in the rational points makes conjugation the identity morphism of `G`. Root
subgroups are not used. The module also proves a twisted form for a pinned automorphism `θ`.

## Declarations

- `characterValues_mul_point`: for rational points `s`, `s'` of a torus and a character `ν`,
  `characterValues (s * s') ν = characterValues s ν * characterValues s' ν`, because
  `rationalCharacterEval` is a monoid homomorphism.
- `innerIso_hom_eq_id_of_commute`: let `G` be a group scheme over a separably closed field `k`
  that is affine and smooth over `k`, and let `n` be a rational point of `G` that commutes with
  every rational point. Then `(G.innerIso n).hom = 𝟙 G`.
- `SplitPinning.characterValues_root_eq_one_of_commute`: assume `k` is separably closed. If
  `rationalPoints.map p.inclusion t` commutes with every `g : rationalPoints G`, then
  `characterValues t (α_a) = 1` for every `a ∈ p.base.support`.
- `SplitPinning.characterValues_root_indexEquiv_eq_of_commute`: assume `k` is separably closed.
  Let `θ : p.Iso p` be a pinned automorphism and suppose that `ι(t)⁻¹ * θ(ι(t))` commutes with
  every rational point of `G`, where `ι = p.inclusion` and `θ` acts on rational points through
  `θ.groupIso.hom`. Then `characterValues t (α_{θ a}) = characterValues t (α_a)` for every
  `a ∈ p.base.support`, where `θ a = θ.indexEquiv a`.

For a set `A` of pinned automorphisms, the last statement gives the hypothesis of
`SplitPinning.exists_fixed_torusPoint_of_simple` (module
`Langlands.Endoscopy.Cover.PinnedFixedTorusLift`) when the field is `ℂ`.

## Proof of `innerIso_hom_eq_id_of_commute`

A smooth scheme over a field is reduced
(`Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field`). Over a
separably closed field it has dense rational points
(`Langlands.AlgebraicGeometry.PointTopology.hasDenseRationalPoints_of_smooth_of_isSepClosed`).
Morphisms from a reduced scheme with dense rational points to a separated scheme are equal when
they agree on rational points
(`Langlands.AlgebraicGeometry.PointTopology.hom_ext_of_denseRationalPoints`). The target here is
affine over `k`, hence separated. By `comp_innerIso_hom` and `constantPoint_self`, conjugation by
`n` sends a rational point `g` to `n * g * n⁻¹`, which is `g` because `n` and `g` commute. So the
underlying morphism of `G.innerIso n` is the identity of `G.X`, and `hom_ext_points` gives the
equality of homomorphisms.

## Proof of `characterValues_root_eq_one_of_commute`

Let `n` be the image of `t` in `G`. By `innerIso_hom_eq_id_of_commute` (`G` is smooth because it
is connected reductive), `G.innerIso n` is the identity, so its differential `Lie.targetMapLinear`
fixes the simple-root vector `X = p.pinning.rootVector a`. The vector `X` lies in the weight space
of `α_a` (`RootPinning.rootVector_mem`), so by
`Langlands.Endoscopy.SimultaneousTransfer.targetMapLinear_innerIso_torusPoint` and
`characterValue_constantPoint_eq_characterValues` the same differential sends `X` to
`characterValues t (α_a) • X`. Hence `characterValues t (α_a) • X = 1 • X`. Since `X ≠ 0`
(`RootPinning.rootVector_ne_zero`), `smul_left_injective` gives `characterValues t (α_a) = 1`.

## Proof of `characterValues_root_indexEquiv_eq_of_commute`

Write `τ = rationalPoints.map (CommGroupScheme.groupHom θ.torusIso.hom) t`, the image of `t` under
the torus part of `θ`. The square `θ.square` gives `θ(ι(t)) = ι(τ)`, so `ι(t)⁻¹ * θ(ι(t))` is the
image `ι(t⁻¹ * τ)` of a torus point. Let `a` be simple. Then `θ a` is simple (`θ.simple_iff`), and
`characterValues_root_eq_one_of_commute` applied to `t⁻¹ * τ` and the simple root `α_{θ a}` gives
`characterValues (t⁻¹ * τ) (α_{θ a}) = 1`. Writing `τ = t * (t⁻¹ * τ)` and using
`characterValues_mul_point`, this gives `characterValues τ (α_{θ a}) = characterValues t (α_{θ a})`.
By `characterValues_map_groupHom`, `characterValues τ (α_{θ a})` is the value at `t` of
`θ.torusIso.hom ≫ α_{θ a}`. This character is `α_a`: by `θ.root_eq a`,
`α_{θ a} = characterLattice.congr θ.torusIso α_a`, and composing with `θ.torusIso.hom` inverts
`characterLattice.congr θ.torusIso`. Hence `characterValues t (α_a) = characterValues t (α_{θ a})`.
