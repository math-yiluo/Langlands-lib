# The coincidence class of two sections

Module `Langlands.Correspondence.Laumon.SectionCoincidenceClass`, namespace
`Langlands.Henniart.Laumon`. It imports `Langlands.MathlibBase` and
`WeilConjectures.TraceFormula.SupportedRestriction`, removes the two instances
`CategoryTheory.sfbRegularAbMonoidal` and
`WeilConjectures.CompletedCoefficientPushforward.hasDerived` (as the other modules of
`Langlands.Correspondence.Laumon` that work with weil-conjectures' trace formula do), and makes
five definitions. It states no proposition. [Lean source](SectionCoincidenceClass.lean)

## Setting and notation

Throughout, `ℓ` is a prime, `k` a field whose characteristic is a prime `p ≠ ℓ`
(`[Fact (ringChar k).Prime]`, `[Fact (ringChar k ≠ ℓ)]`), and `S`, `X`, `D` are objects of
`Over (Spec k)` that are locally of finite type, quasi-compact and separated, that is, separated
`k`-schemes of finite type. For such a scheme `Y`, `Dᵇc(Y)⟦ℚ̄_ℓ⟧` is weil-conjectures' category
of bounded constructible complexes with coefficients the condensed ring object
`Profinite.padicAlgClRingObj ℓ` of `PadicAlgCl ℓ`, Mathlib's algebraic closure of `ℚ_ℓ`
(Laumon's `ℚ̄_ℓ`). For a morphism `f` the notation is

- `Lf^*` for `boundedConstructibleUpperStar`, a monoidal functor, with unit isomorphism
  `ℚ̄_ℓ ≅ Lf^* ℚ̄_ℓ` (Mathlib's `Functor.Monoidal.εIso`);
- `Rf^!`, `Rf_!` and `Rf_*` for `boundedConstructibleUpperShriek`,
  `boundedConstructibleLowerShriek` and `boundedConstructibleLowerStar`, with the adjunctions
  `Rf_! ⊣ Rf^!` (`boundedConstructibleUpperShriekAdjunction`) and `Lf^* ⊣ Rf_*`
  (`boundedConstructibleUpperStarLowerStarAdjunction`);
- `ω_Y = Ra_Y^! ℚ̄_ℓ` for the dualizing complex (`dualizingComplex'`), with the composition
  isomorphism `Rf^! ω_Y ≅ ω_{Y'}` for `f : Y' ⟶ Y` (`dualizingComplexComp`); a *Borel–Moore
  section* of `Y` is a morphism `ℚ̄_ℓ,Y ⟶ ω_Y` (`BorelMooreSection`).

A *section* of `p : X ⟶ S` is a morphism `σ : S ⟶ X` with `σ ≫ p = 𝟙 S`. For two sections `σ`
and `τ`, a cartesian square `i₁ ≫ σ = i₂ ≫ τ` (Mathlib's `IsPullback i₁ i₂ σ τ`) with vertex `D`
exhibits `D` as the *coincidence scheme* `S ×_{σ, X, τ} S` of `σ` and `τ`, the locus where the
two sections agree; `i₁` and `i₂` are its two maps to `S`.

## The definitions

**`sectionClass ℓ p σ hσ`.** For `p : X ⟶ S` and a section `σ` of `p` (`hσ : σ ≫ p = 𝟙 S`),
the morphism `ℚ̄_ℓ,S ⟶ Rσ^! Rp^! ℚ̄_ℓ,S` given by the composite

`ℚ̄_ℓ,S ≅ R(𝟙 S)^! ℚ̄_ℓ,S = R(σ ≫ p)^! ℚ̄_ℓ,S ≅ Rσ^! Rp^! ℚ̄_ℓ,S`

of the inverse of the identity isomorphism `boundedConstructibleUpperShriekId`, the transport
along `hσ` (`eqToHom`) and the composition isomorphism
`boundedConstructibleUpperShriekComp_padicAlgCl ℓ σ p`, all at the unit `ℚ̄_ℓ,S`.

*Origin.* This is the fundamental class of the section in the sense of SGA 4½, Cycle 2.3.1
(printed p. 144), read without a purity isomorphism. There, for `Y` closed in `X`, `X` smooth over
`S` of relative dimension `N`, `i : Y ⟶ X` and `f = g ∘ i : Y ⟶ S` flat with fibres of dimension
`d`, the trace morphism `Tr_f` is an element of `Hom(ℤ/n, Rf^! ℤ/n(−d)[−2d])`, and through
`Rf^! = Ri^! Rg^!` and the purity isomorphism `Rg^! ℤ/n = ℤ/n(N)[2N]` it becomes the cohomology
class `cl(Y) ∈ H^{2c}_Y(X, ℤ/n(c))`, `c = N − d`. For `Y = σ(S)` the morphism `f` is the identity
of `S`, `d = 0`, and its trace morphism is the identity; read through `R(𝟙 S)^! = Rσ^! Rp^!` it is
the composite above. When `p` is smooth of relative dimension `1`, composing with a purity
isomorphism `Rp^! ℚ̄_ℓ ≅ ℚ̄_ℓ(1)[2]` would give the class of `σ(S)` in `H²_{σ(S)}(X, ℚ̄_ℓ(1))`,
which for the divisor `σ(S)` is the class of the divisor (SGA 4½, Cycle, Lemme 2.3.6, printed
p. 147, comparing with Définition 2.1.2, printed p. 138). The Lean definition uses no purity
isomorphism and makes sense for every `p` with a section. SGA 4½ works with coefficients `ℤ/n`,
`n` invertible on the schemes; the definition here is made directly with weil-conjectures'
`ℚ̄_ℓ` operations, and the comparison with the cycle class is an explanation of where it comes
from, not a statement of this file.

**`coincidenceLowerShriekBaseChangeIso sq`.** For a cartesian square `sq : IsPullback i₁ i₂ σ τ`,
the compact-support base change isomorphism `Lτ^* Rσ_! ≅ Ri₂_! Li₁^*` of functors
`Dᵇc(S)⟦ℚ̄_ℓ⟧ ⥤ Dᵇc(S)⟦ℚ̄_ℓ⟧`: weil-conjectures' base change morphism
`boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq`, an isomorphism by
`isIso_boundedConstructibleLowerShriekBaseChange_padicAlgCl`.

**`coincidenceUpperShriekLowerStarIso sq`.** The right adjoint form `Rσ^! Rτ_* ≅ Ri₁_* Ri₂^!`
of the same base change: the conjugate (Mathlib's `conjugateIsoEquiv`) of the inverse of
`coincidenceLowerShriekBaseChangeIso sq` with respect to the composite adjunctions
`Rσ_! ⋙ Lτ^* ⊣ Rτ_* ⋙ Rσ^!` and `Li₁^* ⋙ Ri₂_! ⊣ Ri₂^! ⋙ Ri₁_*`.

**`coincidenceRestriction sq M`.** For `M` in `Dᵇc(X)⟦ℚ̄_ℓ⟧`, the base-change exchange

`Li₁^* Rσ^! M ⟶ Ri₂^! Lτ^* M`,

the morphism corresponding under `Li₁^* ⊣ Ri₁_*` to the composite
`Rσ^! M ⟶ Rσ^! Rτ_* Lτ^* M ≅ Ri₁_* Ri₂^! Lτ^* M` of `Rσ^!` of the unit of `Lτ^* ⊣ Rτ_*` and
`coincidenceUpperShriekLowerStarIso sq`. On global sections, and for `σ` a closed immersion (as
it is when `p` is separated), it is the restriction of cohomology with supports
`H^*_{σ(S)}(X, M) ⟶ H^*_D(S, Lτ^* M)` along `τ`, the operation `u^*` of the functoriality
`cl(u^* D) = u^* cl(D)` of SGA 4½, Cycle 2.1.1 (printed p. 138).

The three base-change definitions repeat, for an arbitrary cartesian square, the formulas of
weil-conjectures' `Correspondence.FixedLocus.lowerShriekBaseChangeIso`,
`Correspondence.FixedLocus.upperShriekLowerStarIso` and
`Correspondence.FixedLocus.supportedRestriction`, which are made for the fixed square
`F.isPullback : IsPullback F.ι F.d c.support (diag X)` of a correspondence `c`. For that square
the definitions here unfold to the same terms, so `coincidenceRestriction F.isPullback` is
definitionally `F.supportedRestriction`.

**`coincidenceClass p hσ sq`.** For `p : X ⟶ S`, a section `σ` of `p` and a cartesian square
`sq : IsPullback i₁ i₂ σ τ`, the morphism `ℚ̄_ℓ,D ⟶ Ri₂^! Lτ^* Rp^! ℚ̄_ℓ,S` given by

`ℚ̄_ℓ,D ≅ Li₁^* ℚ̄_ℓ,S --Li₁^* sectionClass--> Li₁^* Rσ^! Rp^! ℚ̄_ℓ,S
  --coincidenceRestriction--> Ri₂^! Lτ^* Rp^! ℚ̄_ℓ,S`,

the unit isomorphism of `Li₁^*` followed by the restriction of the class of `σ` along the square.
In the language of SGA 4½, Cycle 2.1.1 this is the restriction along `τ` of the class of the
divisor `σ(S)`, which is the class of `τ^* σ(S)`, a divisor of `S` supported on the coincidence
scheme, whenever `τ^* σ(S)` is again a Cartier divisor.

**`coincidenceSection p hσ sq θ`.** For a morphism `θ : Lτ^* Rp^! ℚ̄_ℓ,S ⟶ ω_S`, the
Borel–Moore section of `D`

`ℚ̄_ℓ,D --coincidenceClass--> Ri₂^! Lτ^* Rp^! ℚ̄_ℓ,S --Ri₂^! θ--> Ri₂^! ω_S ≅ ω_D`,

the last isomorphism `dualizingComplexComp ℓ i₂`.

## Declarations used

weil-conjectures: `boundedConstructibleUpperStar`, `boundedConstructibleUpperShriek`,
`boundedConstructibleLowerShriek`, `boundedConstructibleLowerStar`,
`boundedConstructibleUpperShriekAdjunction`, `boundedConstructibleUpperStarLowerStarAdjunction`,
`boundedConstructibleUpperShriekId`, `boundedConstructibleUpperShriekComp_padicAlgCl`,
`boundedConstructibleLowerShriekBaseChange_padicAlgCl`,
`isIso_boundedConstructibleLowerShriekBaseChange_padicAlgCl`, `dualizingComplex'`,
`dualizingComplexComp`, `BorelMooreSection` and `Profinite.padicAlgClRingObj`; Mathlib:
`Functor.Monoidal.εIso`, `conjugateIsoEquiv`, `Adjunction.homEquiv`, `IsPullback`, `eqToHom`.
The explanation also cites weil-conjectures' `Correspondence.FixedLocus.lowerShriekBaseChangeIso`,
`Correspondence.FixedLocus.upperShriekLowerStarIso`, `Correspondence.FixedLocus.supportedRestriction`
and `Correspondence.FixedLocus.isPullback`.

## Literature

- SGA 4½: P. Deligne (with J. F. Boutot, A. Grothendieck, L. Illusie and J. L. Verdier),
  *Cohomologie étale*, Lecture Notes in Mathematics 569, Springer (1977); exposé *La classe de
  cohomologie associée à un cycle* (Cycle), by A. Grothendieck, written by P. Deligne: 2.1.1 and
  Définition 2.1.2 (printed p. 138), 2.3.1 (printed p. 144), Lemme 2.3.6 (printed p. 147).
