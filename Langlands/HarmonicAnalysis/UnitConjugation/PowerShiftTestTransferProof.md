# Transfer of test functions along the power shift: proof

The module `Langlands.HarmonicAnalysis.UnitConjugation.PowerShiftTestTransferProof` proves the
proposition `Langlands.HarmonicAnalysis.UnitConjugation.PowerShiftTestTransferStatement.{u}`
of the module `PowerShiftTestTransferStatement` as the theorem
`Langlands.HarmonicAnalysis.UnitConjugation.powerShiftTestTransfer`. The statement is used
unchanged and no hypothesis is added.

For a finite family of nonarchimedean local fields `K i` of characteristic zero,
finite-dimensional `K i`-algebras `C i` with their module topologies, positive exponents
`r i` and a Schwartz–Bruhat function `g` on `∀ i, C i`, the theorem gives a neighborhood `N` of
zero and a Schwartz–Bruhat function `f` with two properties for every `Y ∈ N`. First,
`f (γ⁻¹ Y γ) = g (γ⁻¹ (powerShift r Y) γ)` for every unit `γ`. Second, a unit commutes with
`Y` exactly when it commutes with `powerShift r Y`.

## Route

The statement's page sketches a proof through a contraction in a closed commutative
subalgebra. The proof here uses the normed results of
`Langlands.HarmonicAnalysis.UnitConjugation.PowerShiftRootBound` instead. Coefficient bounds
on the characteristic polynomial of left multiplication, which are invariant under
conjugation, bound the powers of the relevant elements by Cayley–Hamilton. An iteration
`y ↦ π (T - E(y))` by polynomials in `T` with coefficients of norm at most one then recovers
`μ⁻¹ Y` and bounds it. No series and no uniqueness of roots of unity is needed. The test
function is `f = 1_U · (g ∘ powerShift r)` with `U` a compact open and closed product of
closed balls, as the statement's page suggests.

## Declarations

### `powerShift_factor_local`

Let `K` be a nonarchimedean local field of characteristic zero and `C` a finite-dimensional
`K`-algebra with its module topology. Let `r ≠ 0` and let `S ⊆ C` be compact. Then
`Y ↦ (1 + Y) ^ r - 1` is continuous. Moreover there are a neighborhood `N` of `0` and a
compact, open and closed set `U ⊆ C` such that every `Y ∈ N` satisfies:

1. for every unit `γ`, `(1 + γ⁻¹ Y γ) ^ r - 1 ∈ S` implies `γ⁻¹ Y γ ∈ U`;
2. every `w ∈ C` commuting with `(1 + Y) ^ r - 1` commutes with `Y`.

Proof. Give `K` the absolute value `LocalGalois.localNormedField K`, which is complete
(`localNormedField_complete`) and ultrametric (`localNormedField_ultrametric`). Give `C` the
left regular norm `leftRegularNormedRing (Module.finBasis K C)` with
`leftRegularNormedAlgebra`; it is ultrametric (`leftRegularNormedRing_ultrametric`) and keeps
the module topology of `C` definitionally. Then `C` is proper (`FiniteDimensional.proper`).
The compact set `S` is bounded, say by `R`. `powerShift_factor_normed` with this `R` gives `N`
and `R'`. Take `U` to be the closed ball of radius `max R' 1` about `0`. It is compact because
`C` is proper, and open and closed because the norm is ultrametric
(`IsUltrametricDist.isClopen_closedBall`).

### `powerShiftTestTransfer`

Let `S i` be the image of the topological support of `g` under the projection to `C i`; it is
compact. Apply `powerShift_factor_local` to each factor with `S i`, obtaining `N i` and `U i`.
Put `N = ∏ N i`, a neighborhood of zero (`set_pi_mem_nhds`), and `U = ∏ U i`, which is compact
(`isCompact_univ_pi`), open and closed. The map `powerShift r` is continuous, so
`g ∘ powerShift r` is locally constant. Let `f` be its indicator on `U`,
`LocallyConstant.indicator`. It is locally constant, and it has compact support because it
vanishes off the compact closed set `U` (`HasCompactSupport.intro'`).

A unit `γ` of the product has the components `Units.map (Pi.evalMonoidHom C i) γ`, units of
`C i`. Conjugation acts componentwise, and `units_conj_powerShift` gives
`powerShift r (γ⁻¹ Y γ) = γ⁻¹ (powerShift r Y) γ`. Let `Y ∈ N` and put `Y' = γ⁻¹ Y γ`.

1. If `Y' ∈ U`, then `f Y' = g (powerShift r Y')` by definition. If `Y' ∉ U`, then `f Y' = 0`.
   Suppose `g (powerShift r Y') ≠ 0`. Then `powerShift r Y'` lies in the support of `g`, so each
   component `(1 + γ_i⁻¹ Y_i γ_i) ^ (r i) - 1` lies in `S i`. The first property of the factor
   lemma puts every component of `Y'` in `U i`, hence `Y' ∈ U`, a contradiction.
2. Elements of the product commute exactly when all their components commute. A unit
   commuting with `Y i` commutes with `(1 + Y i) ^ (r i) - 1`. Conversely, the second property
   of the factor lemma applies to the component `γ i`.
