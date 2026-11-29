# Slope summands under twisting by a character

Notation is that of `Langlands.Correspondence.Laumon.Slopes`: `E = PadicAlgCl ℓ`,
`f : H →* (Ω ≃ₐ[K] Ω)`, `G^u = localAbsoluteUpperRamificationGroup K Ω u`,
`G^{u+} = upperPlusRamificationGroup K Ω u` (the closure of the union of the `G^v`, `v > u`),
and `V_μ = slopeSummand f A μ`. For `μ > 0`, `V_μ` is the space of vectors fixed by `G^{μ+}`
intersected with the span of the vectors `g v − v`, `g ∈ G^μ`
(`Representation.Coinvariants.ker`); `V_0` is the space fixed by wild inertia; `V_μ = 0` for
`μ < 0`. All groups act through `f`.

The module proves how the slope summands change when `A` is twisted by a character `χ` that
is trivial on `G^{u+}` and nontrivial at some element of `G^u`, `u > 0`, a line of slope `u`.
This is the computation in Katz 1983, pp. 214–215 (the second lemma there, for a line whose
break exceeds all slopes of `V`) and in the proof of Laumon 1987, Proposition (2.1.2.7),
pp. 153–154, here stated summand by summand and without the slope decomposition.

## The groups `G^{u+}`

* `upperPlusRamificationGroup_zero`: `G^{0+}` is `localWildInertia K Ω`; both are defined as
  the same closure, so this holds by definition.
* `localAbsoluteUpperRamificationGroup_le_upperPlus`: `G^v ⊆ G^{u+}` for `u < v`.
* `upperPlusRamificationGroup_antitone`: `u ↦ G^{u+}` is decreasing.
* `upperPlusRamificationGroup_le`: `G^{u+} ⊆ G^u`, because `G^u` is closed
  (`localAbsoluteUpperRamificationGroup_isClosed`) and contains every `G^v`, `v > u`.
* `localWildInertia_le_absoluteInertia`: wild inertia lies in inertia, because inertia is
  closed (`Langlands.LocalGalois.SepClosed.isClosed_absoluteInertia`) and equals `G^0`
  (`Langlands.Ramification.Local.absoluteUpperInertia`), which contains every `G^v`, `v > 0`.

## Elementary facts on slope summands

* `mem_fixedVectors_iff`: membership in `Langlands.fixedVectors ρ S` unfolded.
* `slopeSummand_of_neg`: `V_μ = 0` for `μ < 0`.
* `slopeSummand_le_fixedVectors`: for `μ ≥ 0`, `V_μ` is fixed by `G^{μ+}` (for `μ = 0` by
  `upperPlusRamificationGroup_zero`).
* `slopeSummand_le_ker`: for `μ > 0`, `V_μ` lies in the span of the `g v − v`, `g ∈ G^μ`.
* `slopeSummand_of_eq_on_upperPlus`: two representations `ρ`, `σ` of `H` on the same space that
  agree on the preimage of `G^{u+}` have the same slope summands for every `μ > u`. All the
  groups defining `V_μ` (`G^{μ+}`, `G^μ`, and wild inertia when `μ = 0`) lie in `G^{u+}`, so
  their actions through `ρ` and `σ` coincide.

## Twisting

Let `σ h = c h • ρ h` for a function `c : H → E` with `c h = 1` whenever `f h ∈ G^{u+}`, and
`c h₀ ≠ 1` for some `h₀` with `f h₀ ∈ G^u`, `u > 0`.

`slopeSummand_le_of_smul`: every `ρ`-slope summand of slope `μ < u` lies in the `σ`-slope
summand of slope `u`. A vector `v` of `V_μ` (`0 ≤ μ < u`) is fixed under `ρ` by `G^{μ+}`, which
contains `G^u`. It is then fixed under `σ` by `G^{u+} ⊆ G^u`, where `c = 1`. And
`v = σ(h₀) w − w` for `w = (c h₀ − 1)⁻¹ v`, since `σ(h₀) w = c h₀ · w`; so `v` lies in the span
of the `σ(g) w − w`, `g ∈ G^u`. The case `μ < 0` is trivial.

For a character `χ : H →* Eˣ`, `twist_representation_apply` records that
`FiniteRepresentation.twist χ A` acts by `χ h • A.representation h` on the carrier of `A`.
If `χ` is trivial on the preimage of `G^{u+}`:

* `slopeSummand_twist_of_lt`: for `μ > u` the slope-`μ` summands of `A` and of its twist are
  equal (by `slopeSummand_of_eq_on_upperPlus`);
* `slopeSummand_le_twist`: if moreover `u > 0` and `χ h₀ ≠ 1` with `f h₀ ∈ G^u`, every
  slope-`μ` summand of `A` with `μ < u` lies in the slope-`u` summand of the twist (by
  `slopeSummand_le_of_smul` with `c = χ`);
* `slopeSummand_twist_le`: under the same hypotheses every slope-`μ` summand of the twist with
  `μ < u` lies in the slope-`u` summand of `A` (by `slopeSummand_le_of_smul` with `c = χ⁻¹`,
  since `A` is the twist of the twist by `χ⁻¹`).

## The character line

For `χ : H →* Eˣ`, `ladicCharacterLine χ` of `Langlands.Correspondence.Laumon.SlopeCalculus` is
the line `E` on which `h` acts by `χ h` (`ladicCharacterLine_representation_apply`).

* `finrank_ladicCharacterLine`: its dimension is one; the instance
  `isSimpleOrder_submodule_ladicCharacterLine` records that its only subspaces are `0` and the
  whole line.
* `isIrreducible_of_isSimpleOrder_submodule`: a representation on a space whose subspaces are
  only `0` and the whole space is irreducible; hence `isIrreducible_ladicCharacterLine`.
* `continuous_of_isLadicContinuous_ladicCharacterLine`: if the line is continuous
  (`IsLadicContinuous`), then `h ↦ (χ h : E)` is continuous, by evaluating the endomorphism
  `χ h • 1` of `E` at `1`.
* `exists_finite_of_isLadicDefinedOverFiniteExtension_ladicCharacterLine`: if the line has a
  finite model (`IsLadicDefinedOverFiniteExtension`), the values of `χ` lie in one finite
  extension of `ℚ_ℓ` inside `E`: they are the matrix coefficients in the given basis.
* `isLadicContinuous_twist`, `isLadicDefinedOverFiniteExtension_twist`: twisting a continuous
  representation by a continuous character keeps it continuous (product of continuous maps);
  twisting a representation with a finite model over `L` by a character with values in a
  finite extension `M` gives a finite model over `L ⊔ M`, with the same basis.
* `ladicCharacterLine_break`: if, for some `u > 0`, the slope-`u` summand of the line is the
  whole line, then `χ` is trivial on the preimage of `G^{u+}` (the line is fixed by it) and
  `χ h₀ ≠ 1` for some `h₀` with `f h₀ ∈ G^u` (otherwise the span of the `g x − x`, `g ∈ G^u`,
  is `0`, not the whole line).

`Langlands.Correspondence.Laumon.SwanOneTensorReduction` uses `ladicCharacterLine_break` with
`u = 1`, where the single-slope statement places the line of Swan conductor one.

## Declarations used

The module imports `Langlands.Correspondence.Laumon.SlopeCalculus`,
`Langlands.Galois.Local.ResidueProjectionInertia`,
`Langlands.LocalFactor.Ramification.Herbrand.LocalAbsoluteInertiaProof` and
`Langlands.Representation.Smooth.FixedVectors.OrderProof`. It uses no declaration of
weil-conjectures. Its declarations depend at most on `propext`, `Classical.choice` and
`Quot.sound`.
