# Semisimple discrete series from Blattner models and elliptic moments

`semisimpleDiscreteSeriesParametrizationReduction` proves the implication
`SemisimpleDiscreteSeriesParametrizationReductionStatement` at `u, v, w`.
It assumes A1–A4, A6–A10 of [WP7A](../../../notes/representation/real-reductive-groups-design.md)
and the regular character theorem S13.1 for every Borel structure on the
norm-one group. The conclusion concerns connected linear semisimple groups
with finite centre. Once the compact Cartan is fixed, connectedness gives
inner type and the Cartan gives `R.zeroGroup = ⊤`. These suffice for the
assembly, so it never needs to appeal separately to semisimplicity or
finiteness of the centre.

## Realization and exhaustion

Fix the Borel structure, Haar measure `μ` and compact Cartan `T` in the
conclusion. For each regular parameter `λ`, `exists_blattnerModel_of_cover`
pulls `λ` through the cover of A2, applies A1 with integral half sum upstairs,
and descends the model by A3. This uses the quantifier over all upper groups
in A1 and keeps the model in `Type w`. `IsBlattnerModel.exists_ofParameter`
globalizes the unitarizable module, transfers its strict inequalities and
Blattner spectrum to the canonical Harish-Chandra module, and uses A4 to
obtain an irreducible discrete series. Its split character is trivial.
Admissibility supplies the central character needed for S13.1 at the chosen
Borel structure. A6 identifies the resulting regular trace on `T`.

For the converse, `hasDiscreteSeriesParameterExhaustion_of_cartanMoments`
takes a nonzero compact-finite vector `x` of the given discrete series `π`.
By A8 the inverse coefficient `f(g) = ⟪x, π(g⁻¹)x⟫` is cuspidal. Its value
at one is `‖x‖²`, so A9 gives a regular parameter and a function with its
Cartan formula having nonzero moment against `f`. The representation just
constructed for that parameter has the same formula. On the regular torus
the numerator characters agree by their differentials and exponential
surjectivity, and the common root denominator is nonzero. Thus replacing
the function by the constructed trace preserves the moment. A10 gives an
equivalence, and transfer of the trace along its inverse labels `π` itself.

This implements the argument of Wallach, *Real Reductive Groups I* (1988),
§§8.7.1–8.7.4, printed pp. 323–325. The passage from compact multiplicities
to the character in §8.7.2 enters through A6. The detection step corresponds
to the contrapositive of §8.7.3(2). The Library uses probability Haar measure
on `T`, integrates over the whole norm-one group in the orbital factor,
and pairs directly with the trace, without complex conjugation. A9 and A10
use only nonvanishing, so the proof needs no Weyl order divisor or formal
degree calculation.

## Equivalence and the two centres

For conjugate parameters `isEquivalent_of_weylConjugate_ofParameter` uses
A7 to identify the regular torus traces. By A10 the moment for the first
representation paired with itself is nonzero. Substitution of the second
trace and another application of A10 give equivalence. In the reverse
direction `HilbertRepresentation.IsEquivalent.eqOn_regularCharacter`
identifies the split characters since the split component is trivial.
`hasTraceOn_of_continuousLinearEquiv` transports the first trace identity
to the second representation. `normOneRegularCharacter` gives equality on
the regular locus, and `isWeylConjugate_of_isEquivalent_ofParameter` applies
A7 on the regular part of `T`.

`exists_equivalent_blattnerModel_ofParameter` applies the conjugacy argument
at the same parameter and differentiates the intertwiner. The resulting
module equivalence intertwines the enveloping actions, so surjectivity
transfers the model's scalar action with the very same algebra character.
For the group centre, `center_le_compactCartanSubgroup` gives the inclusion
in `T`. `discreteSeriesParameterCentreAction` with `compactCartanExponential`
identifies the central scalars with the restriction of the character of
differential `λ − ρ`.

## Parameter conventions

Harish-Chandra, *Discrete Series for Semisimple Lie Groups II* (1966),
§41, Theorem 16, printed p. 96, gives surjectivity and the real Weyl orbit
criterion in the acceptable case. The Library chooses the positive system
determined by `λ`, absorbing the chamber sign. Removing the exponential
of `ρ` from the Weyl denominator leaves the factors `1 − e^(−α)` and
shifts each numerator differential to `sλ − ρ`. The sign `(-1)^q` remains.
Thus the formula uses actual torus characters even when `ρ` alone does
not exponentiate downstairs.

Knapp, *Representation Theory of Semisimple Groups* (1986), Theorem 9.20
and the cover argument, printed pp. 310–311, identifies `W_K` with the
real Cartan Weyl group. His `δ_G` is `ρ`, and integrality of `λ + ρ` is
equivalent to integrality of `λ − ρ` since `2ρ` is a sum of roots. The
kernel argument on p. 311 motivates the model descent assumed in A3.
Borel–Wallach, *Continuous Cohomology, Discrete Subgroups, and
Representations of Reductive Groups*, second edition (2000), II.5.1,
printed p. 40, uses the real form in the simply connected complex group.
Its `χ_Λ` has highest-weight normalization `Λ − ρ`. In Lean this is the
highest-weight witness in `IsInfinitesimalCharacterOfParameter`, with
`Λ = λ` restricted to the compact part and zero split form.
