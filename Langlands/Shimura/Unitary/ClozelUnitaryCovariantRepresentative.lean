import Langlands.Shimura.Unitary.ClozelIntermediateAdelicForms
import Langlands.Shimura.Unitary.ClozelScalarUnitaryNormalization
import Langlands.Global.AdelicCanonicalL2Smoothing

/-! # Continuous representatives with Clozel's scalar covariance -/

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry MeasureTheory Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Shimura.CentralSimpleUnitaryData

open NumberField _root_.Algebra Langlands.GroupScheme Langlands.Global
open Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F] [Ring A] [Algebra E A] [Algebra F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

set_option quotPrecheck false
set_option maxHeartbeats 650000

local notation "R" => CommRingCat.of ℚ
local notation "G" => D.rationalGroupScheme
local notation "U" => D.rationalUnitaryGroupScheme
local notation "S₀" => (Gm (Spec R)).toGrp
local notation "S" => AlgebraInvolution.SchemeModel.scalarTorus D.rationalBasis D.rationalInvolution
local notation "Sₐ" => AdelicGroupPoints ℚ S₀
local notation "Uₐ" => AdelicGroupPoints ℚ U
local notation "scalar" => AdelicGroupPoints.map ℚ S₀ G S
local notation "unitary" => AdelicGroupPoints.map ℚ U G D.rationalUnitaryInclusion
local notation "Γ" => canonicalRationalSubgroup ℚ U
local notation "μ" => canonicalMeasure ℚ U

/-- On the scalar-unitary intersection the unitarization leaves the character unchanged. -/
theorem clozelUnitaryScalarCharacterOnPoints_eq_of_unitary_point (χ : HeckeCharacter ℚ)
    (s : Sₐ) (u : Uₐ) (h : unitary u = scalar s) :
    clozelUnitaryScalarCharacterOnPoints χ s = clozelScalarHeckeCharacterOnPoints χ s := by
  obtain ⟨a, ha, _⟩ := D.clozelUnitaryScalarSigns_of_eq s u h
  apply clozelUnitaryScalarCharacterOnPoints_eq_of_norm_one
  change ‖(χ.onIdeles (clozelScalarAdelicEquiv s) : ℂ)‖ = 1
  rw [← ha]
  have hsq : χ.onIdeles (a : Ideles ℚ) ^ 2 = 1 := by rw [← map_pow, a.property, map_one]
  exact Complex.norm_eq_one_of_pow_eq_one ((mem_rootsOfUnity' 2 _).mp hsq) (by decide)

variable (hU : IsConnectedReductive D.rationalUnitaryGroupScheme)

local notation "π" => canonicalL2RightAction ℚ U centralSplitTorusCharacter.{0} hU

/-- A continuous representative of a scalar-covariant `L²` vector satisfies
Clozel's covariance pointwise, because the canonical measure has full support. -/
def clozelUnitaryCovariantOfL2Representative (χ : Sₐ →ₜ* ℂˣ)
    (v : Lp ℂ 2 μ) (f : C(Uₐ, ℂ))
    (hf : ∀ a ∈ Γ, ∀ x : Uₐ, f (a * x) = f x)
    (hrep : v =ᵐ[μ] fun q => f q.out)
    (hχ : ∀ (s : Sₐ) (a : Uₐ), unitary a = scalar s → π a v = (χ s : ℂ) • v) :
    D.clozelUnitaryCovariantFunctions χ := by
  refine ⟨f, f.continuous, ?_, ?_⟩
  · intro q x
    exact hf _ ((principal_le_rationalSubgroup ℚ U (canonicalRestrictionTorus ℚ U)
      (canonicalRestrictionComponent ℚ U)) ⟨q, rfl⟩) x
  · intro s a x ha
    obtain ⟨b, _, hb⟩ := D.clozelUnitaryScalarSigns_of_eq s a ha
    have hc : Commute a x := hb ▸ D.clozelUnitaryScalarSigns_commute b x
    rw [hc.eq]
    have h₁ : (fun q : CanonicalQuotient ℚ U => (π a v) q) =ᵐ[μ]
        fun q => f (q.out * a) :=
      canonicalL2RightAction_ae_eq (F := ℚ) («G» := U) hU (u := f) hf a (v := v) hrep
    rw [hχ s a ha] at h₁
    have h₂ : (⇑((χ s : ℂ) • v) : CanonicalQuotient ℚ U → ℂ) =ᵐ[μ]
        fun q => (χ s : ℂ) * f q.out :=
      (Lp.coeFn_smul (χ s : ℂ) v).trans (hrep.mono (fun q hq => by
        change (χ s : ℂ) * v q = (χ s : ℂ) * f q.out
        rw [hq]))
    have he : (fun y : Uₐ => f (y * a)) = fun y => (χ s : ℂ) * f y :=
      eq_of_ae_eq_out (F := ℚ) («G» := U) hU
      (f.continuous.comp (continuous_id.mul continuous_const)) (continuous_const.mul f.continuous)
      (fun a' ha' y => by rw [mul_assoc, hf a' ha'])
      (fun a' ha' y => by rw [hf a' ha'])
      (h₁.symm.trans h₂)
    exact congrFun he x

end Langlands.Shimura.CentralSimpleUnitaryData
