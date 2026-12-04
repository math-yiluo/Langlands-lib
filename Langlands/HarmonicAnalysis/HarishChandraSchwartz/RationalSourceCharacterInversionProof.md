# Proof that the source inputs and the transports give VIII.1 (3)

`rationalSourceCharacterInversionReduction` proves
`RationalSourceCharacterInversionReductionStatement`: the four wave-packet
inputs of `RationalSourceSynthesisInputsStatement` and the three transports
of `RationalSourceAssociationTransportStatement` give
`RationalSourceCharacterInversionStatement`, formula (3) of Waldspurger
VIII.1 at one special-vertex compact `K` and the measures normalized by it.

Fix the data of the statement. The proof follows the order of the source
(Waldspurger, VIII.1, printed p. 320): Théorème VIII.1.1 at these data, then
(1) and (2) by Théorème VII.2.5, then (3) by Lemme VII.1.1 (iii) and
Remarque VII.2.4.

1. *Compact and measures.* The vertex in
   `WeakExpansion.IsSpecialVertexCompact` gives `SpecialCompactProperties`
   for `K`. With the Ω-compatibility contained in the apartment axioms and the
   compact-open maximality of `K` contained in `SpecialCompactProperties`, it
   also gives `WaldspurgerSourceNormalization.IsSourceCompactAt i K`. The
   hypothesis that each quotient measure equals `sourceQuotientHaar`, together
   with `sourceQuotientHaar_normalized`, gives `SourceLeviQuotientHaar` at
   every semistandard index. Adding `(d p).compact = K` gives the
   `SourceMeasure.IntrinsicQuotientNormalization` of the compact pictures.
2. *Schwartz membership.* The component-continuity input (Proposition VI.3.1)
   at the given data and `GlobalSynthesis.schwartzMembership_of_componentContinuity`
   show that the weighted synthesis of every smooth section lies in the
   Schwartz space of the height of `ρ`.
3. *VIII.1.1.* `rationalSourceSynthesisSurjectivityReduction` turns the four
   inputs into surjectivity of the synthesis map at these data.
4. *(1) and (2).* `rationalSourceSynthesisHypotheses` gives the inverse
   identity of Théorème VII.2.5 for the comparison `C` and the packet data
   `Q`. `rationalSemistandardDensitySign` gives nonnegativity and dense
   positivity of the density, and `rationalSemistandardModularNormalization`
   gives the modular normalization. With these,
   `fourierInversion_of_synthesisSurjectivity` gives the Fourier inversion
   statement: finiteness (1) and the inversion formula (2).
5. *Remarque VII.2.4.* `Association.associationFormula_of_transport` gives
   the association formula. Its inputs are the dynamic coverage
   `semistandardSpectralDynamicCoverage`, the fiber finiteness
   `semistandardSpectralFiberFiniteness`, the independence of the source
   constants `sourceConstantParabolicIndependence`, the intrinsic quotient
   normalization of step 1, and the coefficient, density and pairing
   transports, each specialized to the given data.
6. *(3).* `characterInversion_of_fourierInversion` combines (1), (2) and the
   association formula into `CharacterInversionStatement`. This is the step
   of the source that uses Lemme VII.1.1 (iii),
   `(E^G_P f̂(ω, P))(g) = d(ω) θ^G_ω(λ(g) f̌)`.

[Waldspurger (2003), VII.1.1 (iii), printed p. 314, and VII.2.4, VII.2.5 and VIII.1, printed p. 320](https://doi.org/10.1017/S1474748003000082)
