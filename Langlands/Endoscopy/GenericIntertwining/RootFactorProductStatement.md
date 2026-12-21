# Additivity and conjugation invariance of products of rank-one factors

Module `Langlands.Endoscopy.GenericIntertwining.RootFactorProductStatement`, importing
`Langlands.Endoscopy.GenericIntertwining.RootFactorProduct`. It states the proposition
`RootFactorProductStatement`.

## Statement

For every group `G` with a topology and every family `std : ι → Parabolic G` of
parabolic decompositions, `RootFactorProductStatement` is the conjunction of:

1. **Additivity.** For every subgroup `M`, every rank-one factor function
   `f : Subgroup G → Subgroup G → Subgroup G → ℂ` and every set `S` of
   decompositions with Levi factor `M`: if the set `{L | IsRootLevi std M L}` is finite,
   then `ScalarAdditiveOn S (chamberDistance std M) (rootFactorProduct std M f)`, that is,
   for `Q, Q', Q'' ∈ S` with
   `chamberDistance std M Q Q'' = chamberDistance std M Q Q' + chamberDistance std M Q' Q''`,
   `r Q Q'' = r Q' Q'' * r Q Q'` for `r = rootFactorProduct std M f`.
2. **Conjugation invariance.** For a Weyl lift `x : Lift D E` (so `x̃ = x.rep` satisfies
   `x̃ D.M x̃⁻¹ = E.M`), rank-one factor functions `f` (for `D.M`) and `f'` (for `E.M`),
   `Q, Q'` with Levi factor `D.M` and `Q₁, Q₁'` with Levi factor `E.M` such that
   `x.Transports Q Q₁` and `x.Transports Q' Q₁'`: if
   `f' (x̃ L x̃⁻¹) (x̃ (Q.P ⊓ L) x̃⁻¹) (x̃ (Q'.P ⊓ L) x̃⁻¹) = f L (Q.P ⊓ L) (Q'.P ⊓ L)`
   for every `L ∈ separatingLevis std D.M Q Q'` (conjugates written with
   `conjugateSubgroup x.rep`), then
   `rootFactorProduct std E.M f' Q₁ Q₁' = rootFactorProduct std D.M f Q Q'`.

## Mathematical content and use

Clause 1 is Arthur's multiplicativity of the normalizing factors,
`r_{P''|P} = r_{P''|P'} r_{P'|P}` when the chamber distance from `P` to `P''` is the
sum of the distances through `P'`. In that case the root hyperplanes separating `P` and
`P''` are exactly those separating `P` and `P'` together with those separating `P'` and
`P''`, and no hyperplane separates both pairs. This is what the factorization over root
hyperplanes gives (Arthur 2013, §2.3, (2.3.3), used in the proof of Proposition 2.3.1,
p. 83 ff.). The conclusion has the form of the hypothesis on the normalizing scalars in
`SameLeviGalleryStatement`.

Clause 2 reduces the invariance `r_{x̃Q'x̃⁻¹|x̃Qx̃⁻¹}(xφ_λ) = r_{Q'|Q}(φ_λ)` of the
normalizing factors to the invariance of the rank-one factors. Arthur uses it in (2.3.8)
and Proposition 2.3.1 to compare the normalized operators for `M` and for a Weyl
conjugate of `M`. Conjugation by `x̃` maps the root Levi subgroups of `D.M` that separate
`Q, Q'` bijectively onto those of `E.M` that separate `Q₁, Q₁'`.

The finiteness hypothesis of clause 1 is needed because `chamberDistance` is a
`Set.ncard`, which is `0` for infinite sets. Clause 2 needs no finiteness hypothesis.
