import Langlands.Shimura.PEL.HarrisPacketSummandDistinguishedCasimir
import Langlands.Shimura.PEL.HarrisGKDeterminationGeometry
import Langlands.Shimura.Unitary.HarrisDistinguishedCompactFactor

/-! # The real skewness relation for a Harris summand -/

noncomputable section

open NumberField _root_.Algebra
open LieAlgebra.SpecialLinear (sl)
open scoped Classical InnerProductSpace Matrix TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Langlands.Shimura.KottwitzReal

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} {D : CentralSimpleUnitaryData E F A n}
  {Φ : (E →+* ℝ) → (F →+* ℂ)} {C : HarrisSignatureCharts D.toSecondKindInvolution n Φ}

local notation "φ" => D.complexLieChartEquiv C
local notation "j" => harrisPacketDistinguishedLie D C
local notation "ν'" =>
  (D.rationalInvolution.baseChange ℝ).lieMultiplier D.injective_algebraMap_real
local notation "J" => signatureMatrix n (n - 1)

/-- In the actual group, the distinguished real trace-zero directions lift to real Lie
directions of multiplier zero. -/
theorem exists_realLift_harrisPacketDistinguishedLie (X : sl (Fin n) ℂ)
    (hX : (X : Matrix (Fin n) (Fin n) ℂ)ᴴ * J + J * (X : Matrix (Fin n) (Fin n) ℂ) = 0) :
    ∃ Y : D.realLieAlgebra, ν' Y = 0 ∧ (1 : ℂ) ⊗ₜ[ℝ] Y = j X := by
  have hr := harrisDistinguishedLie_mem_realForm C.distinguished X hX
  rw [← D.complexLieChartEquiv_image_realForm C] at hr
  obtain ⟨_, ⟨Y, rfl⟩, hY⟩ := hr
  refine ⟨Y, ?_, (φ).injective ?_⟩
  · have hm := congrArg (fun Z : HarrisLieAlgebra n (E →+* ℝ) => Z.factor) hY
    rw [D.complexLieChartEquiv_tmul, one_smul] at hm
    exact_mod_cast (show (ν' Y : ℂ) = 0 from hm)
  · simpa only [harrisPacketDistinguishedLie, LieHom.comp_apply, LieEquiv.coe_toLieHom,
      LieEquiv.apply_symm_apply] using hY

variable (P : RealRepresentation.{u,v,w,h} D C)

set_option backward.isDefEq.respectTransparency true in
/-- The distinguished real Lie algebra acts by skew operators on the compact-finite part
with its inherited Hermitian form. -/
theorem harrisPacketSummandDistinguished_skew (hP : P.IsUnitaryOnNormOne)
    (X : sl (Fin n) ℂ)
    (hX : (X : Matrix (Fin n) (Fin n) ℂ)ᴴ * J + J * (X : Matrix (Fin n) (Fin n) ℂ) = 0)
    (x y : P.finitePart.toSubmodule) :
    inner ℂ (P.lie (j X) x : P.Space) (y : P.Space) +
      inner ℂ (x : P.Space) (P.lie (j X) y : P.Space) = 0 := by
  obtain ⟨Y, hν, hY⟩ := exists_realLift_harrisPacketDistinguishedLie (D := D) (C := C) X hX
  let g (t : ℝ) := D.pointsExp C (t • Y)
  have hg (t : ℝ) : multiplier D.rationalInvolution (g t) = 1 :=
    multiplier_pointsExp_of_ker D C ⟨t • Y, LinearMap.mem_ker.mpr (by simp [hν])⟩
  have hnorm (t : ℝ) : g t ∈ normOne D.rationalInvolution := by
    change (multiplier D.rationalInvolution (g t)) ^ 2 = 1
    rw [hg, one_pow]
  let f (t : ℝ) := inner ℂ (P.action (g t) (x : P.Space)) (P.action (g t) (y : P.Space))
  have hConst : f = fun _ => inner ℂ (x : P.Space) (y : P.Space) :=
    funext fun t => hP ⟨g t, hnorm t⟩ (x : P.Space) (y : P.Space)
  let Z := (1 : ℂ) ⊗ₜ[ℝ] Y
  have hd : HasDerivAt f
      (inner ℂ (x : P.Space) (P.lie Z y : P.Space) +
        inner ℂ (P.lie Z x : P.Space) (y : P.Space)) 0 := by
    have h := (P.differentiates Y x).inner ℂ (P.differentiates Y y)
    simpa only [zero_smul, D.pointsExp_zero C, map_one, one_apply_eq_self] using h
  have hz : HasDerivAt f 0 0 := by
    rw [hConst]
    exact hasDerivAt_const _ _
  rw [← hY, add_comm]
  exact hd.unique hz

variable (S : Submodule ℂ P.finitePart.toSubmodule)

/-- The positive Hermitian form on a summand inherited from the Hilbert realization. -/
@[instance_reducible]
def harrisPacketSummandInnerProductCore : InnerProductSpace.Core ℂ S :=
  InnerProductSpace.toCore (𝕜 := ℂ) (E := ↥S)

/-- On a stable summand, the same skewness relation holds for the restricted action. -/
theorem harrisPacketSummandInnerProductCore_skew (hP : P.IsUnitaryOnNormOne)
    (hL : ∀ X : D.complexLieAlgebra, ∀ x ∈ S, P.lie X x ∈ S)
    (X : sl (Fin n) ℂ)
    (hX : (X : Matrix (Fin n) (Fin n) ℂ)ᴴ * J + J * (X : Matrix (Fin n) (Fin n) ℂ) = 0)
    (x y : S) :
    let b := harrisPacketSummandInnerProductCore P S
    let π := (restrictLieAction P.lie S hL).comp j
    b.inner (π X x) y + b.inner x (π X y) = 0 := by
  exact harrisPacketSummandDistinguished_skew P hP X hX x.val y.val

end Langlands.Shimura.KottwitzReal
