# Torsors over smooth models over a discrete valuation ring

Let `O` be a discrete valuation ring with fraction field `K`, let
`f : 𝒳 ⟶ Spec O` be smooth, and let `j : X ⟶ 𝒳` exhibit `X` as the generic
fibre, through a pullback square
`IsPullback j p f (Spec.map (algebraMap O K))`.

## Results over a trait

* `isOpenImmersion_of_isPullback_trait`: `j` is an open immersion, as the base
  change of the open immersion `Spec K ⟶ Spec O`
  (`isOpenImmersion_spec_fractionRing_of_dvr`).
* `isLocallyNoetherian_of_smooth_trait`: `𝒳` is locally Noetherian (locally of
  finite type over a Noetherian ring).
* `hasNormalStalks_of_smooth_trait`: the stalks of `𝒳` are integrally closed
  domains, by the Library's `smoothNormalDomainStalks` for schemes smooth over
  a normal domain.
* `irreducibleSpace_of_smooth_trait`: if `X` is connected, `𝒳` is irreducible,
  by `TraitModel.irreducibleSpace_of_isPullback` of `TraitModelGeometry`
  (smooth morphisms are universally open).
* `exists_torsor_extension_of_smooth_trait`: if `X` is connected and `t` is a
  geometric point of `X`, a finite geometric `G`-torsor on `X` on whose
  geometric fibre at `t` the kernel of `π₁(X, t) → π₁(𝒳, t ≫ j)` acts
  trivially is the pullback along `j` of a finite geometric `G`-torsor on `𝒳`.
  The four previous facts are exactly the hypotheses of
  `exists_isFiniteGeometricTorsor_extension` in `TorsorExtension`.

## Gluing models over a coproduct

Let `X` be a finite coproduct of pieces `ιX c : Xc c ⟶ X` (a colimit cofan
`hX`) and let `j c : Xc c ⟶ 𝒳 c` be morphisms. `coproductModelMap hX j` is the
induced morphism `X ⟶ ∐ 𝒳`, equal to `j c` followed by the summand inclusion
on each piece (`ι_coproductModelMap`). `isPullback_coproductModelMap` shows:
if, for `p : X ⟶ B` and `η : B ⟶ S`, each piece is the pullback of
`f c : 𝒳 c ⟶ S` along `η` (with `ιX c ≫ p` as second projection), then `X` is
the pullback of `Sigma.desc f : ∐ 𝒳 ⟶ S` along `η`. The proof applies
Mathlib's universality of finite coproducts of schemes
(`FinitaryPreExtensive.isUniversal_finiteCoproducts` and
`IsUniversalColimit.isPullback_of_isColimit_right`).

## Origin

This is derived. The hypotheses on a smooth model over a discrete valuation
ring are standard consequences of smoothness; the extension of torsors is the
case of an open immersion into a normal scheme treated in `TorsorExtension`,
which generalizes SGA 1, Exposé V, Proposition 8.2. The gluing of models over
a finite coproduct is the universality of coproducts in the category of
schemes.
