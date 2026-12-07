# Commutation of segment representations under smooth duality

Module `Langlands.Covering.KazhdanPatterson.KPSegmentCommutationDuality`.

## Mathematical origin

In the proof of Lemma A.7 of Lapid and Mínguez (Selecta Math. 2016, Appendix A), which Kaplan,
Lapid and Zou use for the unlinked case of their Proposition 7.4 (*Classification of irreducible
representations of metaplectic covers of the general linear group over a non-archimedean local
field*, Represent. Theory 27 (2023), p. 1083), one reduces to fewer configurations "upon passing to
the contragredient". This module proves the corresponding transfer for the proposition
`KPSegmentsCommute` of module `KPSegmentCommutation`: if the dual segments commute, so do the
segments.

The ingredients are those of Kaplan, Lapid and Zou: the smooth dual of a normalized induction is
the normalized induction of the smooth dual (§5.1 and Proposition 5.2 (2), pp. 1067 and 1069); the
smooth dual of a metaplectic tensor product of admissible irreducible factors with central
character `ω` is a metaplectic tensor product of their smooth duals with central character
`ω⁻¹`, for the inverse character of the covering kernel (§4.2, (4.8), with Proposition 5.2 (2)); and for a cuspidal segment
`Δ = [a, b]_ρ` the smooth dual of `Z(Δ)_ω` is a representation `Z(Δ^∨)_{ω⁻¹}` of the dual segment
`Δ^∨ = [-b, -a]_{ρ^∨}` (Proposition 7.2, p. 1082). An admissible representation is irreducible
exactly when its smooth dual is, and it is isomorphic to its smooth bidual. The lemmas are internal
to the proof of Proposition 7.4, derived from these cited results.

## Setting

`K s` is a central `rootsOfUnity n F`-cocycle on `GL_s(F)`, the cover of `GL_s(F)` is the
extension of `(K s).pointwiseMul (determinantTwist H c)`, `D s` gives it the topology of a local
split extension, and `ε` is a faithful character of `rootsOfUnity n F`; `ε.inverse` is the inverse
character, and the smooth dual `P.contragredient` of an `ε`-genuine representation is
`ε.inverse`-genuine. `IsKPInducedProduct … B hB π ω P` (module `KPInducedProduct`) says that `P`
is the normalized induction, along the block shape `B`, of a metaplectic tensor product of the
family `π` with central character `ω`. `kpBlockContragredient` (module
`KPMetaplecticTensorDuality`) is the family of smooth duals `(π i)^∨`. `Δ.contragredient`
(module `KPCuspidalSegmentDuality`) is the dual cuspidal segment `[-b, -a]_{ρ^∨}`, for
`ε.inverse`. `KPSegmentContragredientFormulas … Δ` (module `KPSegmentContragredientStatement`)
collects the contragredient formulas of Proposition 7.2 for `Δ`; it holds for the
Kazhdan–Patterson covers by `kpSegmentContragredientStatement`.

## Declarations

- `IsKPInducedProduct.contragredient ha hi hP`: if the factors `π i` are admissible and
  irreducible and `P` is a product of `π` at `ω`, then `P.contragredient` is a product of the
  family `kpBlockContragredient … π` at `ω⁻¹` for `ε.inverse`, and `P` is admissible.
- `kpBlockContragredient_blockPairFamily ha hb h x y`: the factorwise smooth dual of the pair
  family `(x, y)` along `BlockShape.ofPair a b` is the pair family `(x^∨, y^∨)`.
- `blockPairFamily_pred P ha hb h hx hy`: a predicate on representations that holds for `x` and
  for `y` holds for every entry of the pair family `(x, y)`.
- `KPSegmentsCommute.of_contragredient hseg₁ hseg₂ hcomm`: if
  `KPSegmentContragredientFormulas` holds for `Δ₁` and for `Δ₂`, and the dual segments
  `Δ₁.contragredient` and `Δ₂.contragredient` commute for `ε.inverse`, then `Δ₁` and `Δ₂`
  commute for `ε`.
- `kpSegmentsCommute_of_contragredient hζ H hH hn hA c hc ψ hψ D ε hcomm`: the same for the
  Kazhdan–Patterson covers, with the formulas supplied by `kpSegmentContragredientStatement`.

## Proofs

- `IsKPInducedProduct.contragredient`: from `P ≅ Ind τ` with `τ` a metaplectic tensor product,
  `IsGenuineMetaplecticTensorProduct.contragredient` makes `τ^∨` a metaplectic tensor product of
  the duals at `ω⁻¹`, `IsGenuineMetaplecticTensorProduct.isAdmissible` and
  `kpNormalizedInduction_isAdmissible` give admissibility of `τ` and of `Ind τ`, and
  `kpNormalizedInductionContragredientIso` identifies `(Ind τ)^∨` with `Ind (τ^∨)`; the dual of
  `P ≅ Ind τ` completes the isomorphism `Ind (τ^∨) ≅ P^∨`.
- `kpBlockContragredient_blockPairFamily` and `blockPairFamily_pred`: by cases on the two
  blocks.
- `KPSegmentsCommute.of_contragredient`: given `Z₁ = Z(Δ₁)_{ω₁}`, `Z₂ = Z(Δ₂)_{ω₂}` and products
  `P₁₂`, `P₂₁` at `ω`, the formulas give `Z₁^∨ = Z(Δ₁^∨)_{ω₁⁻¹}` and `Z₂^∨ = Z(Δ₂^∨)_{ω₂⁻¹}`; the
  factors are admissible (`IsKPSegmentSocle.isAdmissible`) and irreducible, so
  `IsKPInducedProduct.contragredient` makes `P₁₂^∨` and `P₂₁^∨` products of `(Z₁^∨, Z₂^∨)` and
  `(Z₂^∨, Z₁^∨)` at `ω⁻¹`. The hypothesis gives that they are irreducible and isomorphic.
  `SmoothRep.isIrreducible_contragredient_iff` returns irreducibility of `P₁₂` and `P₂₁`, and the
  bidual isomorphisms `SmoothRep.bidualIso` turn the isomorphism of the duals into
  `P₁₂ ≅ P₂₁`.
- `kpSegmentsCommute_of_contragredient`: apply `KPSegmentsCommute.of_contragredient` to
  `kpSegmentContragredientStatement` for `Δ₁` and `Δ₂`.

## Sources

- E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible representations of
  metaplectic covers of the general linear group over a non-archimedean local field*,
  Represent. Theory 27 (2023), 1041–1087: §4.2 and (4.8), p. 1066; §5.1 and
  Proposition 5.2 (2), pp. 1067 and 1069; Proposition 7.2, p. 1082; Proposition 7.4 and the
  paragraph after it, p. 1083. [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)
- E. Lapid and A. Mínguez, *On parabolic induction on inner forms of the general linear group
  over a non-archimedean local field*, Selecta Math. (N.S.) 22 (2016), 2347–2400, Appendix A,
  proof of Lemma A.7.
