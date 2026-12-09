# Proof of the globalization of exceptional local central characters

The module `Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalizationProof` proves
`KPExceptionalGlobalizationStatement`: for the number field cover of `GL_r(𝔸_K)` of Kazhdan and
Patterson, under the hypotheses of that statement, every exceptional central character of a
principal-series datum of the local cover at a finite place `v` is the restriction, through the
inclusion of the local cover, of an adelic quasicharacter `ω` of the covered power center that
satisfies `IsKPEisensteinCharacter`, has a real exponent `l`, and is exceptional. This is the
globalization input left implicit in the deduction of Corollary II.2.6, p. 127, of Kazhdan and
Patterson, *Metaplectic forms*.

## Declarations

- `WeilHilbertSymbol.kpExceptionalGlobalizationProperties`: under the hypotheses that the lifted
  levels of `D₀ = kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs` are open at almost all places,
  that the local projections are local homeomorphisms, and that `ε` is injective,
  `KPExceptionalGlobalizationProperties` holds for the rational lift
  `kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor`.
- `kpExceptionalGlobalization : KPExceptionalGlobalizationStatement`, obtained by applying the
  previous theorem to the hypotheses of the statement.

## Proof

Fix `v`, local split data `Dv` making `kpFinitePlaceCoverEquiv` a homeomorphism, and a
principal-series datum `P` whose central character `χ = P.centralCharacter` is exceptional. Write
`ι_v = kpFinitePlaceCenterToAdelic` for the inclusion of the center of the covered local torus in
the covered power center.

1. `exists_kpExceptionalBaseCharacter` gives an adelic quasicharacter `ω₀` with real exponent
   `l₀` that satisfies `IsKPEisensteinCharacter` and is exceptional.
2. The restriction `χ₀ = ω₀ ∘ ι_v` is an exceptional local central character
   (`kpExceptionalLocalComponent`), and it is continuous
   (`continuous_kpFinitePlaceCenterToAdelic` and the continuity of `ω₀`).
3. The quotient `ξ = χ · χ₀⁻¹` is continuous. It is trivial on central elements over the identity
   matrix: such an element is a coefficient `b`, where `χ` is the coefficient character
   (`P.coefficient`) and `χ₀` is `ε` of the corresponding global coefficient
   (`kpFinitePlaceAdelicEmbedding_inl` and the restriction of `ω₀` to the coefficients), and the
   two values agree. Its root characters `kpRootPowerCharacter` are trivial, since those of `χ` and
   `χ₀` are equal to the same exceptional values. Hence
   `exists_continuous_character_comp_kpTorusCenterDeterminant` writes `ξ = ψ ∘ det` for a
   continuous character `ψ` of `F_v^×`.
4. `exists_heckeCharacter_finiteComponent_eq` extends `ψ` (transported along
   `finitePlaceCompletionUnitsContinuousMulEquiv v`) to a Hecke character `Ψ` of `K` with
   component `ψ` at `v` and `‖Ψ(x)‖ = ‖x‖^a` for a real `a`; by
   `heckeCharacter_onIdeles_kpPlaceIdeleInclusion_inl`, `Ψ` at the idele of `y ∈ F_v^×` is `ψ(y)`.
5. Set `ω = kpPowerCenterDeterminantTwist D₀ c Ψ ω₀` and `l = l₀ + a`. The twist keeps the
   Eisenstein property, shifts the exponent by `a`, and keeps exceptionality
   (`IsKPEisensteinCharacter.determinantTwist`, `IsKPEisensteinExponent.determinantTwist`,
   `IsKPAdelicExceptionalCharacter.determinantTwist`, with
   `kpNumberFieldAdelicProjection_rationalLift` for the rational lift).
6. For a central element `z`, the idelic determinant of `ι_v z` is the idele at `v` of the local
   determinant of `z` (`kpPowerCenterDeterminant_kpFinitePlaceCenterToAdelic`), so
   `ω(ι_v z) = χ₀(z) · ψ(det z) = χ₀(z) · ξ(z) = χ(z)`.

The elaboration of `kpExceptionalGlobalizationProperties` passes through many identifications of
the completion at `v` with `placeCompletion K (.inl v)`; its heartbeat limit is raised for that
reason.

## Source

Kazhdan and Patterson, *Metaplectic forms*, introduce the inducing quasicharacters of the covered
power center in Section II.1, p. 107, define exceptionality on p. 113, and on p. 114 alter an
exceptional quasicharacter by a Grössencharakter composed with the determinant. Corollary II.2.6,
p. 127, is deduced from Theorems II.2.5 and I.3.5; applying it to a given local exceptional
representation at `v` needs a global exceptional quasicharacter with the given component at `v`,
whose existence the source leaves implicit. The proof here supplies it: it starts from a global
exceptional quasicharacter and corrects its component at `v` by the determinant twist of p. 114.
The required Hecke character is supplied by `Langlands.Global.exists_heckeCharacter_finiteComponent_eq`,
which combines the extension of a unitary local character to a Hecke character with a real power
of the idelic norm. Tate's thesis (1967), Section 2.3, Theorem 2.3.1, pp. 311–312, describes the
corresponding decomposition of a local quasicharacter as a character of the unit group times a
power of the absolute value. This assembly is derived here.
