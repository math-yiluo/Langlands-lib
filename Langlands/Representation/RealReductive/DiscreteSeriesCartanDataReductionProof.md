# Proof that the parametrization of the discrete series gives the data of part (a′)

The theorem `discreteSeriesCartanDataReduction` proves
`DiscreteSeriesCartanDataReductionStatement R` for every real reductive group `R`. The statement
says that Harish-Chandra's parametrization of the discrete series of connected `⁰G`
(`DiscreteSeriesParametrizationStatement R`) implies `DiscreteSeriesCartanDataStatement R`:
every discrete series modulo `A_G` comes with the data that part (a′) of
`DiscreteSeriesCartanCharacterStatement` takes as hypotheses. Both statements are explained on the
page of the module `DiscreteSeriesCartanExpansionReductionStatement`.

## The proof

Fix `R` with connected real points, so `R` is of inner type (`connectedRealPointsInnerType`). Fix
also a θ-stable Cartan subalgebra `𝔥` of split rank `0`, a positive system `P` of its roots, a
Haar measure `μ` on `⁰G` with `⁰G` connected, and a discrete series `δ` modulo `A_G` on which
`A_G` acts by `χ⁻¹`. The data are chosen as follows.

1. `𝔱 = 𝔥 ∩ ⁰𝔤`, the Lie subalgebra `𝔥.comap (R.zeroLieInclusion hR)` of `⁰𝔤`. By
   `isCompactCartan_comap` (module `EllipticCartanZeroGroup`), it is a compact Cartan
   subalgebra of `⁰𝔤`. Each `X ∈ 𝔱` is the element `comapZeroLieInclusion X` of `𝔥`, with the
   same underlying element of `𝔸`.
2. `λ₀` and `μ₀` come from `discreteSeriesCompactCartanCharacterReduction` (module
   `DiscreteSeriesCompactCartanCharacterReductionProof`), applied to the parametrization, to
   `𝔱` and to `δ`. The definition of `IsDiscreteSeriesModuloSplit` supplies its hypotheses:
   irreducibility, `IsDiscreteSeries`, continuity of `χ` and the action of `A_G` by `χ⁻¹`. It
   gives a form `λ₀` on `𝔱` and a measure `μ₀` on `⁰(⁰G)` such that the restriction of `δ` to
   `⁰G` is the discrete series of parameter `λ₀` on `𝔱` (`IsDiscreteSeriesOfParameter`). In
   particular `λ₀` is regular (`IsRegularParameter`).
3. `P₀` comes from `exists_isCartanPositiveSystem_comap` (module `EllipticCartanZeroGroup`),
   applied to `P` and the regular form `λ₀`. It is the set of roots `α` of `𝔥` with
   `⟨λ₀, α|_𝔱⟩ > 0`. It is a positive system of `𝔥`, and the positive system
   `positiveRootsOfForm 𝔱 λ₀` consists of the restrictions to `𝔱` of the roots in `P₀`.

These are the witnesses of `DiscreteSeriesCartanDataStatement`.
