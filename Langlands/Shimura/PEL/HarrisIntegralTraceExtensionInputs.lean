import Langlands.Shimura.PEL.HarrisPseudoCoefficientInputs

/-! # Expansion of irreducible traces in basic traces for the Harris similitude group

The expansion of the trace of an irreducible admissible representation of the Harris
similitude group with central character `χ⁻¹` as an integral combination of traces of
tempered representations with the same dual-infinitesimal-character behaviour and of
traces of basic representations induced from proper cuspidal parabolic subgroups
(Clozel–Delorme 1990, §5.2, after Harish-Chandra and Zuckerman), with the holomorphy of
the latter in the continuous parameter (Clozel–Delorme 1990, Théorème 1) and the
decomposition of their unitary members into tempered representations. The file states
the expansion and does not prove it. -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w a h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)

/-- The traces against `μ` of a family of basic representations `π_{δ,ν}` induced from a
proper cuspidal parabolic subgroup, with central character `χ⁻¹`. The central character
fixes the component of the continuous parameter on the Lie algebra `𝔞_G` of the positive
real scalars, so the parameter runs through an affine slice of `𝔞^*_ℂ`; the family is
indexed by relative coordinates `ν ∈ ℂ^d ≅ (𝔞/𝔞_G)^*_ℂ`, `d > 0`. For a `K_∞`-finite test
function `f`, `ν ↦ trace f ν` is entire. At an imaginary relative parameter `ν = i t`,
`t ∈ ℝ^d`, the restriction to the norm-one group is unitary, the basic representation is
the finite sum of the tempered representations `constituent t k` with central character
`χ⁻¹`, and its trace is the sum of their traces. -/
structure BasicTraceFamily (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁) where
  /-- The dimension of the part `(𝔞/𝔞_G)^*_ℂ` of the continuous parameter left free by the
  central character. -/
  dim : ℕ
  /-- The parabolic subgroup is proper: the free parameter space is not reduced to a point. -/
  dim_pos : 0 < dim
  /-- `trace f ν` is the trace of `f` on the basic representation with relative parameter
  `ν`. -/
  trace : TestFunction σ χ → (Fin dim → ℂ) → ℂ
  /-- The trace of a `K_∞`-finite test function is entire in the parameter. -/
  differentiable_trace (f : TestFunction σ χ) :
    IsLeftCompactFinite D C f.toFun → Differentiable ℂ (trace f)
  /-- The number of irreducible constituents at the imaginary relative parameter `i t`. -/
  length : (Fin dim → ℝ) → ℕ
  /-- The irreducible constituents at the imaginary relative parameter `i t`. -/
  constituent (t : Fin dim → ℝ) : Fin (length t) → RealRepresentation.{u,v,w,h} D C
  /-- The constituents at imaginary parameters are tempered. -/
  isTempered_constituent (t : Fin dim → ℝ) (k : Fin (length t)) :
    (constituent t k).IsTempered μ
  /-- The constituents at imaginary parameters have central character `χ⁻¹`. -/
  hasCentralCharacter_constituent (t : Fin dim → ℝ) (k : Fin (length t)) :
    HasCentralCharacter σ (constituent t k).linearAction χ⁻¹
  /-- At an imaginary parameter the trace is the sum of the traces of the constituents. -/
  trace_imaginary (f : TestFunction σ χ) (hf : IsLeftCompactFinite D C f.toFun)
    (t : Fin dim → ℝ) (c : Fin (length t) → ℂ) :
    (∀ k, (constituent t k).HasTrace μ f.toFun (c k)) →
      trace f (fun l => (t l : ℂ) * Complex.I) = ∑ k, c k

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

/-- For an irreducible coefficient `ρ`, the trace of a `K_∞`-finite test function on an
irreducible admissible representation `P` with central character `χ⁻¹` is an integral
combination `∑ aᵢ tr Qᵢ(f) + ∑ bⱼ tr π_{δⱼ,νⱼ}(f)`. The `Qᵢ` are tempered with central
character `χ⁻¹` and have the dual infinitesimal character of `ρ` exactly when `P` has.
The `π_{δⱼ,ν}` form basic trace families, and only finitely many of their imaginary
parameters have a constituent with the dual infinitesimal character of `ρ`. -/
def HarrisBasicTraceExpansionStatement [FiniteDimensional L W] : Prop :=
  IsIrreducibleCoefficient D ρ →
  ∀ (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁), IsHaarMeasure μ →
  ∀ P : RealRepresentation.{u,v,w,h} D C, HasCentralCharacter σ P.linearAction χ⁻¹ →
    ∃ (m : ℕ) (Q : Fin m → RealRepresentation.{u,v,w,h} D C) (a : Fin m → ℤ)
      (l : ℕ) (B : Fin l → BasicTraceFamily.{u,v,w,h} D C χ μ)
      (ν : (j : Fin l) → Fin (B j).dim → ℂ) (b : Fin l → ℤ),
      (∀ i, (Q i).IsTempered μ ∧ HasCentralCharacter σ (Q i).linearAction χ⁻¹ ∧
        (HasDualInfinitesimalCharacter D C ρ (Q i) ↔ HasDualInfinitesimalCharacter D C ρ P)) ∧
      (∀ j, {t : Fin (B j).dim → ℝ |
        ∃ k, HasDualInfinitesimalCharacter D C ρ ((B j).constituent t k)}.Finite) ∧
      ∀ f : TestFunction σ χ, IsLeftCompactFinite D C f.toFun →
        ∀ c : Fin m → ℂ, (∀ i, (Q i).HasTrace μ f.toFun (c i)) →
          P.HasTrace μ f.toFun
            (∑ i, (a i : ℂ) * c i + ∑ j, (b j : ℂ) * (B j).trace f (ν j))

end Langlands.Shimura.KottwitzReal
