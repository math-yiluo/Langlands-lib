# The finite-origin phase at `∞'` as a lisse lift

The module `Langlands.Correspondence.Laumon.LocalFourierOriginPhaseLiftProof` proves
`LocalFourierOriginPhaseLiftStatement` (module `Langlands.Correspondence.Laumon.LocalFourierOriginPhaseLift`)
as `localFourierOriginPhaseLift`, at all universes `u v w` of the statement. The statement is the
Library's formulation of Laumon (1987), Proposition (2.3.3.1), printed p. 161, Lemme (2.4.2.1) (i)
and (iii), printed p. 162, and (2.5.3), printed pp. 165–167; its Markdown page explains it.

For `ψ ≠ 1`, a compatible system `S`, a functor `K` to bounded constructible complexes on the
affine line and a functor `V` to lisse sheaves on the punctured origin trait `η₀`, with a natural
map `q : K|_{T₀}[-1] ⟶ j₀! V`: if every `K X` is perverse with cohomology sheaves lisse on `𝔾_m`,
`𝓗⁻¹(K X)|η_∞` is tame, and the cone of every `q X` is pulled back from `Spec k`, then
`X ↦ 𝓗⁻¹(𝓕ψ(K X))|η'_∞'` lifts the local Fourier transform `F^(0,∞')` on the inputs `V`.

## Proof

The theorem is the implication `localFourierOriginPhaseLiftReduction`
(`Langlands.Correspondence.Laumon.LocalFourierOriginPhaseLiftReductionProof`, proving
`LocalFourierOriginPhaseLiftReductionStatement`) applied to proofs of its five premises:

1. `infiniteFourierTargetMonodromyNatural` (`Langlands.Correspondence.Laumon.InfiniteFourierTargetMonodromyNatural`):
   `InfiniteFourierTargetMonodromyNaturalStatement`, the generic monodromy of the transform at `∞'`
   is its nearby stalk, naturally in the input (SGA 7 XIII (2.1.4); Laumon (2.3.3.1) (iii));
2. `infiniteFourierGmSingularPoints` (`Langlands.Correspondence.Laumon.InfiniteFourierGmSingularPointsProof`):
   `InfiniteFourierGmSingularPointsStatement`, the singular points of `𝔾_m` at `∞'`;
3. `localFourierChartFunctorialComparison`
   (`Langlands.Correspondence.Laumon.LocalFourierChartFunctorialComparisonProof`):
   `LocalFourierChartFunctorialComparisonStatement`, Laumon's chart comparison (2.4.2.1) for an
   arbitrary morphism of source complexes;
4. `localFourierChartComparison_proof` (`Langlands.Correspondence.Laumon.LocalFourierChartComparisonProof`):
   `LocalFourierChartComparisonStatement`, Laumon's Lemme (2.4.2.1) on the three pointed charts;
5. `localFourierTameVanishing` (`Langlands.Correspondence.Laumon.LocalTameFourierProof`):
   `LocalFourierTameVanishingStatement`, Laumon (2.5.3): `F^(0,∞')` and `F^(∞,0')` of a tame lisse
   input are finite, tame and of the rank of the input, and `F^(∞,∞')` of it vanishes.

`#print axioms localFourierOriginPhaseLift` reports `propext`, `Classical.choice` and
`Quot.sound`.
