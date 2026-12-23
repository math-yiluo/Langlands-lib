# The refined endoscopic element on the norm-one torus

Module: `Langlands.Endoscopy.Rigid.SL2PairingRefinement`, namespace `Langlands.Endoscopy.Rigid`.

When the endoscopic group `H` is itself a torus (the maximal torus `iH : S_H → H` is an
isomorphism) and `q_H ∘ iH = j̄ ∘ q_S ∘ f` for an isomorphism `f : S_H → S`, the transported
element `ṡ_S` of T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184
(2016), §5.3 (printed p. 600) (`IsTransportedRefinement`), restricted to the image of `X_*(S)`
in `Ȳ_+ = X_*(S̄)/I X_*(S)`, recovers the image of `ṡ` in `Z(Ĥ)` (`centerImage`). For the
norm-one torus of a quadratic extension this forces `ṡ_S(q_* y) = (-1)^{coord y}`. Used by
`Langlands.Endoscopy.Rigid.SL2FactorProof`.

## Inner automorphisms on commutative images

- `commute_comp_of_isCommMonObj`: images of points of a commutative group scheme commute.
- `baseChange_comp_innerIso_hom`: conjugation by the image of a point of a commutative group
  scheme is trivial on the image (`Weighted.comp_innerIso_hom_eq_self`,
  `Weighted.commute_baseChange_map`).
- `rationalPoints_map_baseChange_surjective`: a homomorphism surjective on `K`-points is
  surjective on the rational points of its base change to `K`
  (`GaloisPointComparison.baseChangeCoeffEquiv_map`).
- `baseChange_comp_innerIso_hom_of_surjective`: hence, for `f : H → G` surjective on `K`-points
  with `H` commutative, conjugation by any `g ∈ G(K)` is trivial on the image of `f_K`.

## The fundamental group of a torus endoscopic group

- `torusToMaximal`: the homomorphism `T → S_H` given by `i ≫ iH⁻¹` for a homomorphism
  `i : T → H`.
- `mapTo_projection_eq`: for a presentation `a` of `π₁(H)` and a projection `p` of `j̄`
  (`IsTorusProjection`, with `g ∈ H̄(K)` and `e'`), the map `π₁(q_H)` sends the class of a
  cocharacter `ν` of `a.torus` to `p(q_* (torusToMaximal a.inclusion iH ≫ f)_* ν)`. Proof:
  `iH ≫ q_H` is surjective on `K`-points (`hXH.surjective`), so conjugation by `g` is trivial on
  its image, and `a.inclusion ≫ q_H` factors through `torusToMaximal a.inclusion iH ≫ f ≫ q_S`
  followed by `e'` and the torus of the chosen presentation of `π₁(H̄)`
  (`Choice.IsTorusFactorization`). The induced map of
  `GroupScheme.AlgebraicFundamentalGroup.algebraicFundamentalGroupMap` and the identity
  comparison of `algebraicFundamentalGroupComparison` then compute `π₁(q_H)`.
- `centerImage_eq_one_of_forall`, `exists_sS_latticeMap_ne_one`: if `ṡ_S` is trivial on the
  image of `X_*(S)`, then `centerImage s = 1`, since every element of `π₁(H)` is the class of a
  cocharacter of `a.torus` (`Submodule.mkQ_surjective`); contrapositively, if
  `centerImage s ≠ 1`, then `ṡ_S(q_* y) ≠ 1` for some `y ∈ X_*(S)`.

## The sign

- `latticeMap_two_smul_mem_augmentationImage`: if `σ` acts by `-1` on `X_*(S)`, then
  `q_*(2y) = -(σ(q_* y) - q_* y) ∈ I X_*(S)`.
- `sS_latticeMap_eq_neg_one_zpow`: if moreover `X_*(S) ≃ ℤ` by `coord` and `ṡ_S` is
  non-trivial on the image of `X_*(S)`, then `ṡ_S(q_* y) = (-1)^{coord y}`: the value `w` at the
  generator satisfies `w² = 1` by the previous item, every value is a power of `w`, and `w ≠ 1`.

## The quadratic datum

- `IsRefinedEndoscopicDatum.centerImage_ne_one`: for a refined endoscopic datum refining a
  standard datum with `s ≠ 1`, `centerImage s ≠ 1` (the `image` field of
  `IsRefinedEndoscopicDatum`).
- `quadraticDatum_s_ne_one`: the element `s` of `SL2EllipticTorus.quadraticDatum` is not `1`
  (its `(0,0)` entry, `SL2EllipticTorus.sElt_val`).

The module sets `backward.isDefEq.respectTransparency false`, which the unification of base
changes of commutative group schemes with base changes of their underlying group schemes needs.
