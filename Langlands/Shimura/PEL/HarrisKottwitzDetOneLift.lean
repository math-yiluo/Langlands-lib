import Langlands.Shimura.PEL.HarrisKottwitzDetOneRealRepresentation
import Langlands.Shimura.Unitary.HarrisUnitaryExpGK

/-! # Lifting a determinant-one Harris realization -/

noncomputable section

open Algebra NumberField Langlands.Archimedean LieAlgebra.SpecialLinear
open scoped Classical InnerProductSpace LieAlgebra.Pi

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w a h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} {D : CentralSimpleUnitaryData E F A n}
  {Φ : (E →+* ℝ) → (F →+* ℂ)} {C : HarrisSignatureCharts D.toSecondKindInvolution n Φ}

set_option hygiene false in
local notation "I" => E →+* ℝ
set_option hygiene false in
local notation "d" => C.distinguished
set_option hygiene false in
local notation "U" => ↥(HarrisUnitaryGroup n I d)
set_option hygiene false in
local notation "K" => harrisUnitaryCompact n I d
set_option hygiene false in
local notation "S" => HarrisDetOneProduct n d
set_option hygiene false in
local notation "L" => HarrisUnitaryLieAlgebra n I
set_option hygiene false in
local notation "G₁" => ↥(normOne D.rationalInvolution)

variable {hr : 3 ≤ n ∨ ∃ i, i ≠ C.distinguished}
  (T : HarrisDetOneRealRepresentation.{u,h} n (E →+* ℝ) C.distinguished)
  (π : U →* (T.Space →L[ℂ] T.Space)) (k : I → ℤ)
  (hre : harrisDetOneProductRestrict π = T.action)
  (hs : ∀ (z : I → Circle) (x : T.Space),
    π (harrisSignatureCircleScalar n d z) x = harrisScalarPowerCharacter k z • x)
  (hn : 0 < n)

set_option hygiene false in
local notation "chart" => harrisNormOneMatrixChart D C hr
set_option hygiene false in
local notation "ρ" => π.comp (chart).toMonoidHom
set_option hygiene false in
local notation "V" => (continuousFinite (π.comp (K).subtype)).toSubmodule
set_option hygiene false in
local notation "W" => (FiniteVectors.subrepresentation (harrisNormOneCompactAction D C ρ)).toSubmodule

private theorem harrisNormOneCompactAction_comp_chart :
    harrisNormOneCompactAction D C ρ =
      ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp (π.comp (K).subtype) := by
  apply MonoidHom.ext
  intro j
  apply LinearMap.ext
  intro x
  change π (chart (harrisNormOneCompactHom D C j)) x = π j.val x
  rw [harrisNormOneMatrixChart_compact]

private def harrisNormOneLiftCompactEquiv : W ≃ₗ[ℂ] V :=
  LinearEquiv.ofEq _ _
    (congrArg (fun α => (FiniteVectors.subrepresentation α).toSubmodule)
      (harrisNormOneCompactAction_comp_chart (hr := hr) T π))

include hre hs hn in
private def harrisDetOneLiftCompactEquiv : V ≃ₗ[ℂ] T.finitePart :=
  LinearEquiv.ofEq _ _ (by
    have h := finiteVectorSubmodule_harrisDetOneProductRestrict π hs hn K
      harrisSignatureCircleScalar_mem_compact
    rw [hre] at h
    exact h.symm)

private abbrev harrisDetOneLiftMatrixLie : L →ₗ⁅ℂ⁆ Module.End ℂ V :=
  (harrisDetOneLiftCompactEquiv T π k hre hs hn).symm.lieConj.toLieHom.comp
    (extendHarrisTracelessLieAction (fun i => (k i : ℂ)) T.lie)

private theorem harrisDetOneLift_differentiates :
    IsHarrisUnitaryExponentialDifferential π (harrisDetOneLiftMatrixLie T π k hre hs hn) := by
  intro X hX x
  exact hasDerivAt_extendHarrisDetOneProductAction π T.action k hre hs T.finitePart T.lie
    T.differentiates X hX (harrisDetOneLiftCompactEquiv T π k hre hs hn x)

include hre hs hn in
private theorem harrisDetOneLift_continuous : IsContinuousRepresentation π := by
  apply (isContinuousRepresentation_harrisDetOneProductRestrict_iff π hs hn
    (continuous_harrisScalarPowerCharacter k)).mp
  rw [hre]
  exact T.continuous_action

include hre hs hn in
theorem harrisDetOneLift_unitary (hT : ∀ (s : S) (x y : T.Space),
    ⟪T.action s x, T.action s y⟫_ℂ = ⟪x, y⟫_ℂ) :
    ∀ (g : U) (x y : T.Space), ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ := by
  apply (harrisDetOneProductRestrict_unitary_iff π hs
    (norm_harrisScalarPowerCharacter k) hn).mp
  rw [hre]
  exact hT

set_option maxHeartbeats 1000000 in
/-- An action descended from the determinant-one cover and its scalar circles gives a norm-one
Hilbert realization with the transported extension of the traceless Lie action. -/
def HarrisDetOneRealRepresentation.liftNormOne
    (hT : ∀ (s : S) (x y : T.Space), ⟪T.action s x, T.action s y⟫_ℂ = ⟪x, y⟫_ℂ) :
    NormOneRealRepresentation.{u,v,w,h} D C hr := by
  let e := harrisNormOneLiftCompactEquiv (hr := hr) T π
  let η := harrisDetOneLiftMatrixLie T π k hre hs hn
  have hcont := harrisDetOneLift_continuous T π k hre hs hn
  have hirr : IsTopologicallyIrreducible π := by
    apply (isTopologicallyIrreducible_harrisDetOneProductRestrict_iff π hs hn).mp
    rw [hre]
    exact T.irreducible
  have had : Langlands.Archimedean.IsAdmissible π K := by
    apply (isAdmissible_harrisDetOneProductRestrict_iff K
      harrisSignatureCircleScalar_mem_compact π (harrisScalarPowerCharacter k)
      (continuous_harrisScalarPowerCharacter k) hs hn).mp
    rw [hre]
    exact T.admissible
  have hnorm (g : U) (x : T.Space) : ‖π g x‖ = ‖x‖ := by
    have h := harrisDetOneLift_unitary T π k hre hs hn hT g x x
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (π g x), norm_eq_sqrt_re_inner (𝕜 := ℂ) x, h]
  have hd := harrisDetOneLift_differentiates T π k hre hs hn
  have hgk := harrisUnitary_isGKModule_of_exp π η hd hn hcont hnorm
  refine
    { Space := T.Space
      action := ρ
      continuous_action := hcont.comp (((chart).continuous.comp continuous_fst).prodMk continuous_snd)
      irreducible := ?_
      admissible := ?_
      lie := e.symm.lieConj.toLieHom.comp η
      isGKModule := ?_
      differentiates := ?_ }
  · refine ⟨hirr.1, fun J hJ h => hirr.2 J hJ ?_⟩
    intro g x hx
    have hg := h ((chart).symm g) x hx
    change π (chart ((chart).symm g)) x ∈ J at hg
    rwa [ContinuousMulEquiv.apply_symm_apply] at hg
  · rw [harrisNormOneCompactAction_comp_chart (hr := hr) T π]
    exact had
  · apply isGKModule_of_equiv e _ hgk
    intro j x
    apply Subtype.ext
    change π (chart (harrisNormOneCompactHom D C j)) (x : T.Space) = π j.val (x : T.Space)
    rw [harrisNormOneMatrixChart_compact]
  · intro X hX x
    have hx : ((e x : V) : T.Space) = (x : T.Space) := LinearEquiv.coe_ofEq_apply _ x
    have hd' := hd X hX (e x)
    rw [hx] at hd'
    change HasDerivAt (fun t => π (chart ((chart).symm (harrisUnitaryExpCurve X hX t))) (x : T.Space))
      (η X (e x) : T.Space) (0 : ℝ)
    simp only [ContinuousMulEquiv.apply_symm_apply]
    exact hd'

variable (hT : ∀ (s : S) (x y : T.Space), ⟪T.action s x, T.action s y⟫_ℂ = ⟪x, y⟫_ℂ)

theorem HarrisDetOneRealRepresentation.liftNormOne_finitePart :
    (T.liftNormOne (hr := hr) π k hre hs hn hT).finitePart = T.finitePart := by
  change W = T.finitePart
  rw [harrisNormOneCompactAction_comp_chart (hr := hr) T π]
  have h := finiteVectorSubmodule_harrisDetOneProductRestrict π hs hn K
    harrisSignatureCircleScalar_mem_compact
  rw [hre] at h
  exact h.symm

theorem HarrisDetOneRealRepresentation.liftNormOne_commonCharacter_iff
    {V₀ : Type a} [AddCommGroup V₀] [Module ℂ V₀]
    (ξ : L →ₗ⁅ℂ⁆ Module.End ℂ V₀)
    (hc : ∀ i, ξ (harrisScalarLieDirection i) = (k i : ℂ) • 1) :
    HasCommonInfinitesimalCharacter ξ (T.liftNormOne (hr := hr) π k hre hs hn hT).lie ↔
      HasCommonInfinitesimalCharacter (ξ.comp harrisTracelessLieInclusion) T.lie := by
  change HasCommonInfinitesimalCharacter ξ
    ((harrisNormOneLiftCompactEquiv (hr := hr) T π).symm.lieConj.toLieHom.comp
      (harrisDetOneLiftMatrixLie T π k hre hs hn)) ↔ _
  rw [commonCharacter_conj_iff, harrisDetOneLiftMatrixLie, commonCharacter_conj_iff]
  exact hasCommonInfinitesimalCharacter_extendHarrisTracelessLieAction_iff hn _ ξ T.lie hc

end Langlands.Shimura.KottwitzReal
