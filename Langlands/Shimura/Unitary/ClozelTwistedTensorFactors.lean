import Langlands.Shimura.PEL.RightFrame.HarrisClozelSimilitudeLocalOccurrence
import Langlands.Shimura.Unitary.ClozelMultiplierTwistedPair
import Langlands.Shimura.Unitary.SimilitudeAutomorphicTensorFactors

/-! # The norm-twisted similitude tensor realization -/

noncomputable section

open NumberField CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

namespace Langlands.Shimura.CentralSimpleUnitaryData

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.Archimedean Langlands.Global AdelicGroupPoints
open Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
  (unitaryFiniteAdelicInclusion adelicPointsContinuousEquiv_unitary_ofFinite)

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [Ring A] [Algebra F A] [Algebra E A]
  [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} {D : CentralSimpleUnitaryData E F A n}
  {Φ : (E →+* ℝ) → (F →+* ℂ)} {C : HarrisSignatureCharts D.toSecondKindInvolution n Φ}

local notation "χK" => D.clozelCompactMultiplierCharacter C
local notation "χf" => D.clozelFiniteMultiplierCharacter
local notation "T" => D.clozelMultiplierTwistAutomorphicForms C
local notation "dχ" => D.clozelMultiplierLieCharacter C

omit [IsScalarTower ℚ F A] in
set_option maxHeartbeats 850000 in
private theorem automorphicKAction_clozelMultiplierTwist (e : ℕ) (k : D.archimedeanCentralizer C)
    (f : D.automorphicForms C) :
    D.automorphicKAction C k (T e f) = T e ((χK e k : ℂ) • D.automorphicKAction C k f) := by
  apply D.automorphicToSmooth_injective C
  change D.smoothTranslation (k.val, 1)
      (D.clozelMultiplierTwistSmooth e (D.automorphicToSmooth C f)) =
    D.clozelMultiplierTwistSmooth e
      ((D.clozelMultiplierNormOnPoints e (k.val, 1) : ℂ) •
        D.smoothTranslation (k.val, 1) (D.automorphicToSmooth C f))
  exact D.smoothTranslation_clozelMultiplierTwistSmooth e (k.val, 1) _

omit [IsScalarTower ℚ F A] in
set_option maxHeartbeats 850000 in
private theorem automorphicFiniteAction_clozelMultiplierTwist (e : ℕ)
    (h : D.rationalInvolution.FiniteAdelicPoints) (f : D.automorphicForms C) :
    D.automorphicFiniteAction C h (T e f) = T e ((χf e h : ℂ) • D.automorphicFiniteAction C h f) := by
  apply D.automorphicToSmooth_injective C
  change D.smoothTranslation (1, h) (D.clozelMultiplierTwistSmooth e (D.automorphicToSmooth C f)) =
    D.clozelMultiplierTwistSmooth e
      ((D.clozelMultiplierNormOnPoints e (1, h) : ℂ) •
        D.smoothTranslation (1, h) (D.automorphicToSmooth C f))
  exact D.smoothTranslation_clozelMultiplierTwistSmooth e (1, h) _

set_option maxHeartbeats 850000 in
private theorem automorphicLie_clozelMultiplierTwist (e : ℕ) (X : D.complexLieAlgebra)
    (f : D.automorphicForms C) :
    D.automorphicLie C X (T e f) = T e (D.automorphicLie C X f + dχ e X • f) := by
  apply D.automorphicToSmooth_injective C
  change D.smoothLie C X (D.clozelMultiplierTwistSmooth e (D.automorphicToSmooth C f)) =
    D.clozelMultiplierTwistSmooth e (D.automorphicToSmooth C (D.automorphicLie C X f + dχ e X • f))
  rw [map_add, map_smul, D.automorphicToSmooth_automorphicLie]
  exact D.smoothLie_clozelMultiplierTwistSmooth C e X _

variable {W : Type} [AddCommGroup W] [Module ℂ W]
  {Ψ : W →ₗ[ℂ] D.automorphicForms C} (S : D.AutomorphicTensorFactors C Ψ)

set_option maxHeartbeats 2300000 in
/-- The norm twist has the same tensor realization with the compact, Lie,
and finite actions twisted by the multiplier and its differential. -/
def AutomorphicTensorFactors.multiplierTwist (e : ℕ) :
    D.AutomorphicTensorFactors C (T e ∘ₗ Ψ) where
  archimedean := S.archimedean
  compactAction := Langlands.twist (χK e).toMonoidHom S.compactAction
  lieAction := D.clozelMultiplierLieTwist C S.lieAction e
  isGKModule := D.isGKModule_clozelMultiplierTwist C S.lieAction S.compactAction e S.isGKModule
  archimedeanIrreducible :=
    D.isIrreducibleGKModule_clozelMultiplierTwist C S.lieAction S.compactAction e S.archimedeanIrreducible
  archimedeanAdmissible :=
    D.isAdmissibleGKModule_clozelMultiplierTwist C S.compactAction e S.archimedeanAdmissible
  finite := S.finite
  finiteAction := Langlands.twist (χf e).toMonoidHom S.finiteAction
  finiteIrreducible := (Langlands.isIrreducible_twist_iff _ _).mpr S.finiteIrreducible
  finiteAdmissible := (Langlands.isAdmissible_twist_iff _ _
    (D.isOpen_ker_clozelFiniteMultiplierCharacter e)).mpr S.finiteAdmissible
  realization := S.realization
  intertwinesCompact k t := by
    change T e (Ψ (S.realization (((χK e k : ℂ) • S.compactAction k).rTensor S.finite t))) =
      D.automorphicKAction C k (T e (Ψ (S.realization t)))
    rw [LinearMap.rTensor_smul, LinearMap.smul_apply, map_smul, map_smul,
      S.intertwinesCompact, automorphicKAction_clozelMultiplierTwist]
  intertwinesLie X t := by
    have hX : D.clozelMultiplierLieTwist C S.lieAction e X =
        S.lieAction X + dχ e X • (LinearMap.id : Module.End ℂ S.archimedean) := by
      ext v
      exact D.clozelMultiplierLieTwist_apply C S.lieAction e X v
    change T e (Ψ (S.realization ((D.clozelMultiplierLieTwist C S.lieAction e X).rTensor S.finite t))) =
      D.automorphicLie C X (T e (Ψ (S.realization t)))
    rw [hX, LinearMap.rTensor_add, LinearMap.rTensor_smul, LinearMap.rTensor_id,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add, map_add,
      map_smul, map_smul, S.intertwinesLie, automorphicLie_clozelMultiplierTwist]
  intertwinesFinite h t := by
    change T e (Ψ (S.realization (((χf e h : ℂ) • S.finiteAction h).lTensor S.archimedean t))) =
      D.automorphicFiniteAction C h (T e (Ψ (S.realization t)))
    rw [LinearMap.lTensor_smul, LinearMap.smul_apply, map_smul, map_smul,
      S.intertwinesFinite, automorphicFiniteAction_clozelMultiplierTwist]

variable {r : ℕ} {D₀ : CentralSimpleUnitaryData E F A (r + 1)}

omit [IsScalarTower E F A] in
set_option maxHeartbeats 850000 in
/-- The finite multiplier twist is trivial on the adelic unitary group. -/
theorem clozelFiniteMultiplierCharacter_unitary (e : ℕ)
    (u : FiniteAdelicGroupPoints ℚ D₀.rationalUnitaryGroupScheme) :
    D₀.clozelFiniteMultiplierCharacter e (unitaryFiniteAdelicInclusion D₀ u) = 1 := by
  change D₀.clozelMultiplierNormOnPoints e (1, unitaryFiniteAdelicInclusion D₀ u) = 1
  rw [← adelicPointsContinuousEquiv_unitary_ofFinite D₀]
  change D₀.clozelMultiplierNormTwist e
    (D₀.adelicPointsContinuousEquiv.symm (D₀.adelicPointsContinuousEquiv _)) = 1
  rw [ContinuousMulEquiv.symm_apply_apply, D₀.clozelMultiplierNormTwist_unitary]

end Langlands.Shimura.CentralSimpleUnitaryData
