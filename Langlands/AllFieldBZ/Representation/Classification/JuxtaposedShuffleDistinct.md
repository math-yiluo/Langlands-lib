# Distinct tensors for juxtaposed shuffles

This helper of the proof of
`Langlands.AllFieldBZ.Classification.JuxtaposedSegmentSocleReverseProductStructure`
(Zelevinsky 1980, Proposition 4.6, step (1), juxtaposed case) restates the
results of `Langlands.Representation.Classification.JuxtaposedShuffleDistinct`,
proved there for `p`-adic fields, for a nonarchimedean local field package. It
gives the multiplicity one of the shuffle constituents.

Fix `r > 0` and a supercuspidal representation `A` of `GL_r`. For a shuffle set
`S ⊆ Fin (q + l)`, the shuffle tensor is the external tensor product
`FiniteTensor.externalSmoothObject (shuffleFactors T A S l 0)` of the factors
`ν^(e_S(k)) A`.

## Results

- `eq_of_segmentFactor_equiv`: for natural numbers `a, b`, an equivalence
  between `ν^a A` and `ν^b A` forces `a = b`.
- `eq_of_shuffleTensor_equiv`: two shuffle sets `S, S'` of size `q` with
  equivalent shuffle tensors are equal.

## Proofs

`eq_of_segmentFactor_equiv`: the published
`Langlands.AllFieldBZ.CuspidalSupport.cuspidalDatum_eq_of_equiv` turns the
equivalence into an equality of cuspidal data
`⟨r, [A]⟩.twist a = ⟨r, [A]⟩.twist b`. The published
`cuspidalIntegralTwistFreeness` and `CuspidalDatum.integralTwist_injective` then
give `a = b`.

`eq_of_shuffleTensor_equiv`: by `eq_of_shuffleExponent_eq`, it suffices to show
that the two exponent functions agree at every position `k`. Each factor is
irreducible and nontrivial. Restricting the equivalence of tensors along
`MonoidHom.mulSingle _ k` (`equivComp`, with the factor actions computed by
`external_mulSingle_tprod`) and applying
`Langlands.CuspidalSupport.nonempty_equiv_of_factor_actions` gives an
equivalence between the `k`-th factors `ν^(e_S(k)) A` and `ν^(e_{S'}(k)) A`.
Both exponents are natural numbers (`exists_natCast_shuffleExponent`), so
`eq_of_segmentFactor_equiv` makes them equal.
