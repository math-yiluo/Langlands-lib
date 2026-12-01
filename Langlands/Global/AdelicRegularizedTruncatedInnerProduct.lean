import Langlands.Global.ArthurNormOneTruncation
import Langlands.Global.AdelicGroupHaarMeasure
import Langlands.Analysis.Meromorphic.LinearCoordinates

/-! # The regularized inner product of truncated automorphic forms

Lapid 2011, §5.2 (p.320), after Jacquet–Lapid–Rogawski 1999. For a standard parabolic subgroup
`P`, automorphic forms `φ`, `ψ ∈ 𝒜_P`, a truncation parameter `T`, which Lapid takes sufficiently
regular in the positive Weyl chamber of `𝔞_0^G` (p.318), and `ω ∈ 𝔞_{0,ℂ}^*`, Lapid's
`ω`-twisted integral with the cone `χ_C = τ̂_P` is

`I_P(φ, ψ, τ̂_P, T, ω) = ∑_{Q ⊆ P} ∫_{Q(F) \ G(𝔸)¹} Λ^{T,Q}φ(g) · conj(Λ^{T,Q}ψ(g)) ·
  e^{⟨ω, H_Q(g)⟩} τ_Q^P(H_Q(g) − T) τ̂_P(H_P(g) − T) dg`.

In that setting it converges for `Re ω` in a suitable cone and has a meromorphic continuation in
`ω` with hyperplane singularities; at a point where the continuation is holomorphic, Lapid's
`I_P(φ, ψ, τ̂_P, T, ω)` is its value. The definitions below accept arbitrary functions `φ`, `ψ`
on `G(𝔸)`, any `T ∈ 𝔞_0` and any `ω₀`: a value at `ω₀` requires absolute convergence on a
nonempty open set and a continuation holomorphic at `ω₀`, and the regularized value is `0` when
there is none.

* `parabolicNormOneSubgroup`: the rational points `P(F)` inside `G(𝔸)¹`, a discrete subgroup.
* `parabolicNormOneQuotientMeasure`: the quotient measure on `P(F) \ G(𝔸)¹` of a measure on
  `G(𝔸)¹`.
* `twistedPairingIntegrand`: the integrand of the `Q`-term.
* `twistedTruncatedInnerProduct`: the sum of the integrals.
* `IsTwistedTruncatedInnerProductConvergent`: all integrands are integrable.
* `HasRegularizedTruncatedInnerProduct`: a value of the meromorphic continuation.
* `regularizedTruncatedInnerProduct`: Lapid's regularized `I_P(φ, ψ, τ̂_P, T, ω)`. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false

namespace Langlands.Global.ArthurTruncation

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace AdelicGroupPoints
  ArthurParabolicSpaces

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T}

section Quotients

variable (i ν)

/-- The rational points `P(F)` of the standard parabolic subgroup `P` with `Δ_0^P = J`, as a
subgroup of `G(𝔸)¹`: the rational points of `G` whose image in `G(𝔸)` lies in the image of
`P(F)`. -/
def parabolicNormOneSubgroup (J : Set (characterLattice T)) : Subgroup (normOneSubgroup F G) :=
  rationalNormOneSubgroup F G ⊓
    (parabolicRationalImage (Standard.parabolicHom i ν J)).comap (normOneSubgroup F G).subtype

omit [Mono i.hom.hom.left] in
theorem isDiscrete_parabolicNormOneSubgroup (J : Set (characterLattice T)) :
    IsDiscrete (parabolicNormOneSubgroup i ν J : Set (normOneSubgroup F G)) :=
  IsDiscrete.mono (isDiscrete_rationalNormOneSubgroup F G) inf_le_left

/-- The measure on `P(F) \ G(𝔸)¹` induced by a measure `μ₁` on `G(𝔸)¹`: the push-forward of
the restriction of `μ₁` to the chosen Borel fundamental domain of `LeftCosetFundamentalDomain`.
For a Haar measure `μ₁` it is the quotient of `μ₁` by the counting measure on `P(F)`, independent
of the fundamental domain. -/
def parabolicNormOneQuotientMeasure (J : Set (characterLattice T))
    (μ₁ : Measure (normOneSubgroup F G)) :
    Measure (LeftCosetSpace (parabolicNormOneSubgroup i ν J)) :=
  LeftCosetSpace.discreteQuotientMeasure (parabolicNormOneSubgroup i ν J)
    (isDiscrete_parabolicNormOneSubgroup i ν J) μ₁

end Quotients

section Integrals

variable (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)}
  (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

/-- The integrand of the `Q`-term of Lapid's `ω`-twisted integral `I_P(φ, ψ, τ̂_P, T, ω)`, for the
standard parabolic subgroups `Q ⊆ P` with `Δ_0^Q = SQ`, `Δ_0^P = SP`:
`Λ^{T,Q}φ(x) · conj(Λ^{T,Q}ψ(x)) · e^{⟨ω, H_Q(x)⟩} · τ_Q^P(H_0(x) − T) · τ̂_P(H_0(x) − T)`.
Here `H_Q(x) ∈ 𝔞_Q ⊆ 𝔞_0` is the projection (`ArthurRelative.levelProjection`) of the height
`H_0(x)`, and `τ_Q^P`, `τ̂_P = τ̂_P^G` only depend on the relevant components of their argument.
`Λ^{T,Q}` is `relativeTruncation`, whose `R`-summand carries Arthur's sign `(−1)^{dim 𝔞_R^Q}`;
Lapid's display (p.312) has `(−1)^{dim 𝔞_R^G}`, which multiplies each truncation by the real sign
`(−1)^{dim 𝔞_Q^G}`. This sign cancels in `Λ^{T,Q}φ · conj(Λ^{T,Q}ψ)`, so the product is Lapid's. -/
def twistedPairingIntegrand (SQ SP : Finset (characterLattice T)) (Tp : V T)
    (ω : V T →ₗ[ℝ] ℂ) (φ ψ : AdelicGroupPoints F G → ℂ) (x : AdelicGroupPoints F G) : ℂ :=
  relativeTruncation hG hi D hK hρ SQ Tp φ x *
      (starRingEnd ℂ) (relativeTruncation hG hi D hK hρ SQ Tp ψ x) *
    Complex.exp (ω (ArthurRelative.levelProjection hG hi ν D (SQ : Set (characterLattice T))
      (height hi hK hρ x))) *
    (ArthurRelative.tau hG hi ν D (SQ : Set (characterLattice T)) (SP : Set (characterLattice T))
      (height hi hK hρ x - Tp) : ℂ) *
    (ArthurRelative.tauHat hG hi ν D (SP : Set (characterLattice T)) (simpleRelativeRoots i ν)
      (height hi hK hρ x - Tp) : ℂ)

/-- Lapid's `ω`-twisted integral `I_P(φ, ψ, τ̂_P, T, ω)` (Lapid 2011, p.320, with `χ_C = τ̂_P`)
for the standard parabolic subgroup `P` with `Δ_0^P = SP`: the sum over `Q ⊆ P` of the integrals
of `twistedPairingIntegrand` over `Q(F) \ G(𝔸)¹` for the quotient measure of `μ₁` (each integral
is `0` if its integrand is not integrable). -/
def twistedTruncatedInnerProduct (μ₁ : Measure (normOneSubgroup F G))
    (SP : Finset (characterLattice T)) (Tp : V T) (φ ψ : AdelicGroupPoints F G → ℂ)
    (ω : V T →ₗ[ℝ] ℂ) : ℂ :=
  ∑ SQ ∈ SP.powerset,
    ∫ q, twistedPairingIntegrand hG hi D hK hρ SQ SP Tp ω φ ψ
        ((q.out : normOneSubgroup F G) : AdelicGroupPoints F G)
      ∂(parabolicNormOneQuotientMeasure i ν (SQ : Set (characterLattice T)) μ₁)

/-- The integrals defining `twistedTruncatedInnerProduct` all converge absolutely at `ω`. -/
def IsTwistedTruncatedInnerProductConvergent (μ₁ : Measure (normOneSubgroup F G))
    (SP : Finset (characterLattice T)) (Tp : V T) (φ ψ : AdelicGroupPoints F G → ℂ)
    (ω : V T →ₗ[ℝ] ℂ) : Prop :=
  ∀ SQ ∈ SP.powerset,
    Integrable (fun q => twistedPairingIntegrand hG hi D hK hρ SQ SP Tp ω φ ψ
        ((q.out : normOneSubgroup F G) : AdelicGroupPoints F G))
      (parabolicNormOneQuotientMeasure i ν (SQ : Set (characterLattice T)) μ₁)

/-- `v` is the value at `ω₀ ∈ 𝔞_{0,ℂ}^*` of the meromorphic continuation of
`ω ↦ I_P(φ, ψ, τ̂_P, T, ω)`: some function `I`, meromorphic in linear coordinates with a domain of
holomorphy `U` containing `ω₀`, agrees with the absolutely convergent integral
`twistedTruncatedInnerProduct` on a nonempty set `W` open in linear coordinates, and `I ω₀ = v`. -/
def HasRegularizedTruncatedInnerProduct (μ₁ : Measure (normOneSubgroup F G))
    (SP : Finset (characterLattice T)) (Tp : V T) (φ ψ : AdelicGroupPoints F G → ℂ)
    (ω₀ : V T →ₗ[ℝ] ℂ) (v : ℂ) : Prop :=
  ∃ (I : (V T →ₗ[ℝ] ℂ) → ℂ) (U W : Set (V T →ₗ[ℝ] ℂ)),
    Langlands.Analysis.Meromorphic.IsMeromorphicInCoordinatesOn I U ∧ ω₀ ∈ U ∧ I ω₀ = v ∧
    (∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] (V T →ₗ[ℝ] ℂ)), IsOpen (e ⁻¹' W)) ∧ W.Nonempty ∧
    ∀ ω ∈ W, IsTwistedTruncatedInnerProductConvergent hG hi D hK hρ μ₁ SP Tp φ ψ ω ∧
      I ω = twistedTruncatedInnerProduct hG hi D hK hρ μ₁ SP Tp φ ψ ω

/-- **Lapid's regularized integral `I_P(φ, ψ, τ̂_P, T, ω₀)`** (Lapid 2011, §5.2, after
Jacquet–Lapid–Rogawski 1999): the value at `ω₀` of the meromorphic continuation of the
`ω`-twisted integral `twistedTruncatedInnerProduct`, when a continuation holomorphic at `ω₀`
exists (`HasRegularizedTruncatedInnerProduct`), and `0` otherwise. -/
def regularizedTruncatedInnerProduct (μ₁ : Measure (normOneSubgroup F G))
    (SP : Finset (characterLattice T)) (Tp : V T) (φ ψ : AdelicGroupPoints F G → ℂ)
    (ω₀ : V T →ₗ[ℝ] ℂ) : ℂ :=
  if h : ∃ v, HasRegularizedTruncatedInnerProduct hG hi D hK hρ μ₁ SP Tp φ ψ ω₀ v then
    h.choose
  else 0

end Integrals

end Langlands.Global.ArthurTruncation
