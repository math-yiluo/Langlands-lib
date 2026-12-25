# Proof of global support and exhaustion from the product character comparison

`heckeGlobalSupport` proves
[HeckeGlobalSupportStatement](HeckeGlobalSupport.md). This is the
preliminary comparison of Arthur, *The Endoscopic Classification of
Representations*, §§3.4–3.5 (Proposition 3.4.1, Corollaries 3.4.2–3.4.3
and Proposition 3.5.1), and of Mok, *Endoscopic classification of
representations of quasi-split unitary groups*, arXiv:1206.0882v5, §4.3.
The Lean proof assembles results that are already stated as hypotheses of
the statement: the general lemmas `PreliminaryLemmas` and `ProductLemmas`,
and the statements `HeckePreliminaryStatement`,
`HeckeProductBlocksStatement`, `HeckeComparisonStatement` and
`HeckeExhaustionStatement`. Apart from the independence of the characters
from the chosen models, the proof consists of applications of these
hypotheses and definitional unfoldings.

Fix a simple family `J`, counted resolutions `H : J.Resolutions` of the
discrete spectra of its simple data, spectral bounds `H.SpectralBounds t c`
at every excluded label, and `LocalModels`: at every excluded label
\((t,c)\), with \(t\ge 0\) and \((t,c)\) not of the form
\((t(\psi),c(\psi))\), one choice `M` of irreducible models whose
expansion `J.expansion t c M` satisfies `Localizes`.

## The characters do not depend on the models

`HeckeSystem.SimpleFamily.expansion_character` shows that for two choices
`M`, `M'` of models at the same label the character functions of
`J.expansion t c M` and `J.expansion t c M'` are equal. By definition the
character at an index `l` and a compatible family `X` is the operator trace
of the model `(M l).val` acting on the member of `X` at the datum of `l`.
The third component of `HeckeDiscrete.Realizes`, which is part of every
model, says that this trace is the character `D.character` of the
corresponding copy in the discrete spectrum. So both traces equal the same
character, and `funext` gives the equality of functions.

`HeckeSystem.SimpleFamily.isolates_of_models` transports `Isolates` from
`M` to `M'`. `Isolates` asks for an `OrbitBlock` containing each index, and
`OrbitBlock` is `PositiveCharacters.OrbitBlock` for the character function
and the coefficients of the expansion. The index type `J.Index t c` and the
coefficients, the positive weight of the datum times the isotypic
multiplicity, do not involve the models, so the two expansions agree there
by definition. After unfolding `Isolates` and `OrbitBlock`, rewriting with
the equality of character functions turns the goal into the hypothesis.

## The character inputs

At an excluded label let `M` be the models supplied by `LocalModels`.

- `H.traceable t c` gives the trace class hypothesis of
  `HeckeWeightsStatement`, which is the field `weights` of
  `PreliminaryLemmas`, applied with the fields `multiplicity`, `leading` and
  `positive`. Its second conjunct, at `M`, contains the implication from
  `J.Bounded t c` to `(J.expansion t c M).Bounded`.
- `H.bounded t c` derives `J.Bounded t c` from the spectral bounds, so the
  expansion is bounded.
- The second conjunct of `HeckeProductBlocksStatement`, applied to
  `ProductLemmas`, this expansion and its boundedness, turns `Localizes`
  into `Isolates` for `M`.
- `isolates_of_models` gives `Isolates` for every choice of models at the
  label.

`H.characterInputs` combines this with the spectral bounds (finite
multiplicities come from the counted spectra) into `J.CharacterInputs`,
the first conclusion.

## The induction step

Now fix ranks `R`, the preliminary data `D : J.Preliminary R` and the
lower-degree hypothesis `R.Below N`. `HeckePreliminaryStatement`, applied
to `PreliminaryLemmas`, `J`, `R`, `D` and `R.Below N`, has two conjuncts.

- **Exclusion.** At an excluded label with \(t\ge0\), the first conjunct
  gives `J.OffImage t c`, the field `comparison`. Then
  `H.empty_of_offImage` with the fields `weights`, `multiplicity`,
  `leading` and `positive` of `PreliminaryLemmas`, the spectral bounds,
  `J.OffImage t c`, the models from `LocalModels` and their `Isolates`
  gives, for every simple datum, an empty fibre and vanishing compression
  traces on all tests. These are the fields `empty` and `trace`.
- **Support and exhaustion.** The second conjunct, applied to
  `J.CharacterInputs`, gives `Supported` and `Exhaustive` for every stage
  `G := J.stage e`.

For each simple datum `e`, apply `HeckeExhaustionStatement` to the stage
`G`. Its injectivity hypothesis on the Hecke class map is the first
component of `D.classifies : P.Classifies D.M`, since the parameter of
`J.stage e` is `P` by definition.

- Its first conjunct takes `Exhaustive` and the isotypic partition
  `(D.spectral 0 le_rfl e).partition` of the spectral system at radius
  \(0\), and gives `Decomposition`.
- Its second conjunct takes the fields `levels`, `descent`, `term` and
  `sum` of `PreliminaryLemmas`, `HeckeComparisonStatement` and `Supported`.
  For every \(t\ge 0\), with the proper system `D.proper t ht e`, it gives
  the invariant and stable parameter expansions `ParameterExpansion` for
  the forms `I` and `L` of that system.
