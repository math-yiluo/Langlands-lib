# Harish-Chandra's compact Cartan formula on the multiplier-one Harris group from the identity component

The module `Langlands.Representation.RealReductive.Bridge.HarrisIdentityComponentCompactCartanReduction`
proves that the compact Cartan character formula for inner-type groups with connected `⁰G`
(`DiscreteSeriesCompactCartanCharacterStatement`, from Harish-Chandra's Theorem 16), applied to
the identity component of the Harris similitude group, implies the formula on the
multiplier-one Harris group `H = ker ν`, provided the three descent statements of
`HarrisIdentityComponentDescentStatement` hold.

## The statement

`HarrisIdentityComponentCompactCartanReductionStatement D C` is the implication

```
DiscreteSeriesCompactCartanCharacterStatement R° →
  HarrisIdentityComponentDescentStatement D C →
    HarrisMultiplierOneCompactCartanCharacterStatement D C
```

with `R° = (harrisSimilitude D C).identityComponent`.

- `DiscreteSeriesCompactCartanCharacterStatement` (module
  `Langlands.Representation.RealReductive.DiscreteSeriesCompactCartanCharacterStatement`)
  formulates the compact Cartan character result for a linear real reductive group `R` of
  inner type with connected `⁰G`. The character identity comes from Harish-Chandra's
  Theorem 16 (*Discrete series for semisimple Lie groups II*, Acta Math. 116 (1966), §41,
  printed p. 96) in the acceptable equal-rank setting of §§39–40, printed p. 90. The paired
  Markdown of `DiscreteSeriesCompactCartanCharacterStatement` explains the passage to groups
  with compact centre and the shift of the parameter lattice on the actual torus.

  Its inputs are an irreducible discrete series `π` of `R` on which the split component acts
  by `η⁻¹` for a continuous character `η`, a Haar measure `μ` on `⁰G`, and a compact Cartan
  subalgebra `𝔱` of the Lie algebra of the reductive group `S = R.zeroReductive hR` on `⁰G`.
  Its conclusion chooses a parameter `λ` on `𝔱` and a Haar measure `μ₀` on `S.zeroGroup`
  with `Measure.map Subtype.val μ₀ = μ`, such that the restriction `δ` of `π` to `⁰G` is the
  discrete series of parameter `λ` at `μ₀` (`IsDiscreteSeriesOfParameter`). It also gives a
  regular character function `Θ` of `π` at `η` and `μ` (`IsRegularCharacterFunction`) that
  satisfies the formula of `λ` (`IsDiscreteSeriesCharacterFormula`, applied to the
  restriction of `Θ` to `S.zeroGroup`), and a Harish-Chandra module of `δ` on which the centre
  of the enveloping algebra acts by the infinitesimal character of `λ`
  (`IsInfinitesimalCharacterOfParameter`).
- `HarrisIdentityComponentDescentStatement D C` (module
  `Langlands.Representation.RealReductive.Bridge.HarrisIdentityComponentDescentStatement`) is the
  conjunction of the transfer, torus and infinitesimal character statements, which pass from
  `R°` to the Harris coordinates on `H`.
- `HarrisMultiplierOneCompactCartanCharacterStatement D C` (module
  `Langlands.Representation.RealReductive.Bridge.HarrisMultiplierOneCompactCartanCharacterStatement`)
  is the formula on `H` for every regular character function of an irreducible summand of a
  Harris discrete series.

The universe parameters of `DiscreteSeriesCompactCartanCharacterStatement` are `w, w, h`:
the ambient real algebra of `R°` and its group of points live in the universe `w` of the
algebra `A`, and the representation spaces have the universe `h` of the Harris
representations. The instance
`Module.Finite ℚ A` that `harrisSimilitude` and its identity component need is
`D.finite_rat`.

The module does not prove `DiscreteSeriesCompactCartanCharacterStatement` or
`HarrisIdentityComponentDescentStatement`.

## The proof

`harrisMultiplierOneCompactCartanCharacterExistence_of_descent` derives the existence form
`HarrisMultiplierOneCompactCartanCharacterExistenceStatement D C` (module
`Langlands.Representation.RealReductive.Bridge.HarrisMultiplierOneCompactCartanCharacterReduction`)
from the two premises. Fix the data of the existence statement: a character `χ` of the centre,
a Haar measure `μ` on the norm-one section, a Harris discrete series `P` with central character
`χ⁻¹` and an irreducible `(𝔤, K∞)`-submodule `S` of its compact-finite vectors.

1. The transfer statement, applied to these data, says that the action
   `π = harrisIdentityComponentRepresentation P _ hχ S hK hL` of `G⁰` on the closure of `S` is
   irreducible and a discrete series of `R°` for the measure
   `harrisIdentityComponentZeroMeasure D C μ`, and gives a continuous character `η` of the split
   component by whose inverse it acts. It also says that every regular character function of `π`
   is, through `harrisIdentityComponentZeroGroupEquiv D C : ⁰G° ≃ H`, a regular character
   function of `harrisSummandAction` (`IsMultiplierOneRegularCharacter`).
2. The torus statement says that `𝔱 = harrisIdentityComponentTorus D C` is a compact Cartan
   subalgebra.
3. `DiscreteSeriesCompactCartanCharacterStatement R°` is applied with the inner-type proof
   `isInnerType_harrisIdentityComponent D C`, the connectedness
   `connectedSpace_harrisIdentityComponent_zeroGroup D C`, the Haar measure
   `harrisIdentityComponentZeroMeasure D C μ` on `⁰G°` of step 1 (Haar by
   `isHaarMeasure_harrisIdentityComponentZeroMeasure`), the subalgebra `𝔱`, and `π` and `η`.
   It gives `λ`; a Haar measure on `S°.zeroGroup` pushing forward to that measure, which the
   proof does not use further; the parameter properties `IsHarishChandraParameter` and
   `IsRegularParameter` (the second and third components of `IsDiscreteSeriesOfParameter`);
   `Θ`, a regular character function of `π` at `η` and the measure of step 1, satisfying
   `IsDiscreteSeriesCharacterFormula 𝔱 λ`; and the Harish-Chandra module data `(ρ, dπ, χ')`.
4. The torus statement, applied to `λ`, gives the coordinate weight `lamH` with
   `IsHarrisTorusWeight D C λ lamH`, distinct entries in each block, the integrality of
   `lamH τ c - ((n - 1)/2 - c)`, and the Harris diagonal formula for every function satisfying
   the formula of `λ`; in particular for `Θ`.
5. The infinitesimal character statement, applied to `P`, `S`, `λ`, `lamH` and the
   Harish-Chandra module, gives the action of the Gelfand central elements on `S` by
   `VermaShifted.character n` of `c ↦ lamH τ c - c + (n - 1)/2`.

The witness of the existence statement is `lamH`, with the regular character function
`g ↦ Θ((harrisIdentityComponentZeroGroupEquiv D C).symm g)` on `H`; its regularity comes from
step 1 and its formula at regular diagonal elements from step 4.

`harrisIdentityComponentCompactCartanReduction` proves
`HarrisIdentityComponentCompactCartanReductionStatement D C` by composing this deduction with
`harrisMultiplierOneCompactCartanCharacterReduction D C`, which turns the existence statement
into `HarrisMultiplierOneCompactCartanCharacterStatement D C`.

The local instances of the file give `H = ker ν` and `⁰G°` the Borel σ-algebras, as the
statements it combines use them; the elaboration of the deduction needs a raised heartbeat
limit (`maxHeartbeats 2000000`).
