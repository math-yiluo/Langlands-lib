import Langlands.Shimura.PEL.HarrisNonEllipticDeformation
import Langlands.Shimura.PEL.HarrisPseudoCoefficientStableOrbitalReduction
import Langlands.Shimura.PEL.HarrisRealLeviRetraction
import Langlands.Shimura.PEL.HarrisRealUnipotentBCH
import Langlands.Shimura.Unitary.SignatureEllipticEigenbasis

/-! # The real Witt Levi and regular adjoint displacement -/

noncomputable section

open NumberField Matrix
open Langlands.Algebra.RankOneMatrix
open scoped Classical TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

variable {r : ℕ} {E F A : Type*}
  [Field E] [NumberField E] [IsTotallyReal E] [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  (D : CentralSimpleUnitaryData E F A (r + 2))
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 2) Φ)

local notation "B" => ℝ ⊗[ℚ] A
local notation "G" => AlgebraInvolution.Points D.rationalInvolution ℝ
local notation "P" => harrisRealIsotropicLineStabilizer D C (Nat.succ_pos r)
local notation "𝔫" => harrisRealWittPositive D C
local notation "Mat" => Matrix (Fin (r + 2)) (Fin (r + 2)) ℂ
local notation "a" => (0 : Fin (r + 2))
local notation "b" => Fin.last (r + 1)
local notation "hab" => harrisWitt_indices_ne r
local notation "hr" => Nat.succ_pos r
local notation "W" => harrisRealWittEvaluation D C

/-- The real Witt Levi is the fixed subgroup of the parabolic retraction. -/
def harrisRealWittLeviSubgroup : Subgroup P :=
  (harrisRealLeviRetraction D C).eqLocus (MonoidHom.id P)

private theorem wittBasis_first :
    wittBasis hab (Pi.single a (1 : ℂ)) = harrisIsotropicColumn hr := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [wittBasis, Ne.symm hab]
  · have hb : (j.castSucc : Fin (r + 2)) ≠ b := Fin.castSucc_ne_last j
    by_cases hj : j = 0
    · subst j
      simp [wittBasis, harrisIsotropicColumn]
    · have ha : (j.castSucc : Fin (r + 2)) ≠ a :=
        fun h => hj (Fin.ext (congrArg (fun i : Fin (r + 2) => i.val) h))
      simp [wittBasis, harrisIsotropicColumn, ha, hb, hj]

private theorem wittConjugation_mulVec_eq (U : Mat) (v : Fin (r + 2) → ℂ) :
    wittConjugation hab U *ᵥ wittBasis hab v = wittBasis hab (U *ᵥ v) := by
  change Matrix.toLinAlgEquiv' (Matrix.toLinAlgEquiv'.symm
    ((wittBasis hab).conjAlgEquiv ℂ (Matrix.toLinAlgEquiv' U))) (wittBasis hab v) = _
  simp only [AlgEquiv.apply_symm_apply, LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, Matrix.toLinAlgEquiv'_apply]

/-- A real point whose distinguished Witt matrix preserves the weight spaces comes
from the Witt Levi. -/
theorem exists_harrisRealWittLevi_of_preserves_weights (g : G)
    (hg : ∀ i j, weight a b i ≠ weight a b j → W (g.val.1 : B) i j = 0) :
    ∃ p : P, (p : G) = g ∧ p ∈ harrisRealWittLeviSubgroup D C := by
  let U := W (g.val.1 : B)
  let v : Fin (r + 2) → ℂ := Pi.single a 1
  have hv : U *ᵥ v = U a a • v := by
    dsimp only [v]
    rw [Matrix.mulVec_single_one]
    funext i
    by_cases hi : i = a
    · subst i
      simp [Matrix.col_apply]
    · have hw : weight a b i ≠ weight a b a := by
        have hle : weight a b i ≤ 0 := weight_le_zero hi
        rw [weight_left]
        omega
      simp [Matrix.col_apply, Pi.single_eq_of_ne hi, show U i a = 0 from hg i a hw]
  have hscalar : U a a ≠ 0 := by
    intro hzero
    have hv0 : U *ᵥ v = 0 := by rw [hv, hzero, zero_smul]
    let V := W (↑(g.val.1⁻¹ : Bˣ) : B)
    have hVU : V * U = 1 := by
      dsimp only [V, U]
      rw [← map_mul, Units.inv_mul, map_one]
    have h := congrArg (fun x => V *ᵥ x) hv0
    rw [Matrix.mulVec_mulVec, hVU, Matrix.one_mulVec, Matrix.mulVec_zero] at h
    simpa [v] using congrFun h a
  let chart := C.realSimilitudesEquiv D.totallyRealBasis
  have hp : g ∈ P := by
    change chart g ∈ harrisIsotropicLineStabilizer hr
    apply (mem_harrisIsotropicLineStabilizer_iff hr _).mpr
    refine ⟨Units.mk0 (U a a) hscalar, ?_⟩
    have he : (harrisMatrixAt C.distinguished (chart g) : Mat) =
        wittConjugation hab U := by
      exact ((wittConjugation hab).apply_symm_apply _).symm
    rw [he, ← wittBasis_first, wittConjugation_mulVec_eq, show Pi.single a 1 = v from rfl,
      hv, map_smul]
    rfl
  let p : P := ⟨g, hp⟩
  refine ⟨p, rfl, ?_⟩
  change harrisRealLeviRetraction D C p = p
  apply Subtype.ext
  apply (AlgebraInvolution.baseChange D.rationalInvolution ℝ).underlyingUnit_injective
    D.injective_algebraMap_real
  apply Units.ext
  change (((harrisRealLeviRetraction D C p : P) : G).val.1 : B) = ((p : G).val.1 : B)
  rw [harrisRealLeviRetraction_value]
  change harrisRealLeviProjection D C (g.val.1 : B) = (g.val.1 : B)
  apply (D.realMatrixEquiv C).injective
  funext τ
  by_cases hτ : τ = C.distinguished
  · subst τ
    apply (wittConjugation hab).symm.injective
    change W (harrisRealLeviProjection D C (g.val.1 : B)) = U
    rw [harrisRealLeviProjection_witt]
    ext i j
    rw [leviMatrixProjection_apply]
    by_cases hij : weight a b i = weight a b j
    · rw [ite_eq_left hij]
    · rw [ite_eq_right hij, show U i j = 0 from hg i j hij]
  · exact harrisRealLeviProjection_other D C _ τ hτ

/-- If the distinguished Witt matrix of a point is diagonal with distinct values
on different weights, its centralizer lies in the Witt Levi. -/
theorem exists_harrisRealWittLevi_of_commute (g s : G) (d : Fin (r + 2) → ℂ)
    (hs : W (s.val.1 : B) = diagonal d)
    (hd : ∀ i j, d i = d j → weight a b i = weight a b j) (hgs : Commute g s) :
    ∃ p : P, (p : G) = g ∧ p ∈ harrisRealWittLeviSubgroup D C := by
  apply exists_harrisRealWittLevi_of_preserves_weights D C g
  have h := (commute_iff_pointMatrices D C g s).mp hgs C.distinguished
  have h' : W (g.val.1 : B) * W (s.val.1 : B) = W (s.val.1 : B) * W (g.val.1 : B) := by
    change D.realMatrixEquiv C (g.val.1 : B) C.distinguished *
        D.realMatrixEquiv C (s.val.1 : B) C.distinguished =
      D.realMatrixEquiv C (s.val.1 : B) C.distinguished *
        D.realMatrixEquiv C (g.val.1 : B) C.distinguished at h
    simpa only [harrisRealWittEvaluation_apply, map_mul] using
      congrArg (wittConjugation hab).symm h
  rw [hs, mul_diagonal_eq_diagonal_mul_iff] at h'
  exact fun i j hij => h' i j (fun h => hij (hd i j h))

private theorem injective_eigenvalue_of_nodup {g : Mat} (U : Matˣ) (d : Fin (r + 2) → ℂ)
    (hU : g * U.val = U.val * diagonal d) (hreg : g.charpoly.roots.Nodup) :
    Function.Injective d := by
  rw [charpoly_roots_eq_of_mul_eq_diagonal _ U _ hU] at hreg
  intro i j hij
  exact Multiset.inj_on_of_nodup_map hreg i (Finset.mem_univ i) j (Finset.mem_univ j) hij

/-- Dividing out the positive split scalar preserves regular semisimplicity. -/
theorem isRegularSemisimple_normalized (g : G) (hg : IsRegularSemisimple D C g) :
    IsRegularSemisimple D C (normalized D.rationalInvolution g).val := by
  intro τ
  let M := pointMatrices D C g τ
  let c := (scale D.rationalInvolution g : ℝ)⁻¹
  obtain ⟨U, d, hU⟩ := exists_eigenframe_of_isSemisimple M (hg.isSemisimple D C τ)
  have hd := injective_eigenvalue_of_nodup U d hU (hg τ)
  have hscaled : (c • M) * U.val = U.val * diagonal (c • d) := by
    rw [Matrix.smul_mul, hU, diagonal_smul, Matrix.mul_smul]
  rw [pointMatrices_normalized, charpoly_roots_eq_of_mul_eq_diagonal _ U _ hscaled]
  apply (Finset.nodup _).map
  have hc : c ≠ 0 := inv_ne_zero (scale D.rationalInvolution g).ne_zero
  exact fun i j hij => hd (smul_right_injective ℂ hc hij)

private theorem eq_zero_of_cube_zero_of_commute
    {g X : Mat} (hreg : g.charpoly.roots.Nodup) (hss : Module.End.IsSemisimple g.toLin')
    (hX : Commute X g)
    (hnil : X ^ 3 = 0) : X = 0 := by
  obtain ⟨U, d, hU⟩ := exists_eigenframe_of_isSemisimple g hss
  have hd := injective_eigenvalue_of_nodup U d hU hreg
  have hg : g = (U : Mat) * diagonal d * (↑U⁻¹ : Mat) := by
    rw [← hU, mul_assoc, Units.mul_inv, mul_one]
  rw [hg] at hX
  let Y := (↑U⁻¹ : Mat) * X * (U : Mat)
  have hdiag : Y = diagonal fun i => Y i i := by
    ext i j
    by_cases hij : i = j
    · subst j
      rw [diagonal_apply_eq]
    · rw [diagonal_apply_ne _ hij]
      exact (commute_conj_diagonal_iff U X d).mp hX.eq i j (fun h => hij (hd h))
  have hY : Y ^ 3 = 0 := by
    simpa only [Y, pow_succ, pow_zero, one_mul, mul_assoc, Units.mul_inv_cancel_left,
      zero_mul, mul_zero] using congrArg (fun T => (↑U⁻¹ : Mat) * T * (U : Mat)) hnil
  have hzero : Y = 0 := by
    rw [hdiag, diagonal_pow] at hY
    have hentry (i : Fin (r + 2)) : Y i i = 0 := by
      apply eq_zero_of_pow_eq_zero (n := 3)
      simpa only [diagonal_apply_eq, Pi.pow_apply, Matrix.zero_apply] using congrFun₂ hY i i
    calc
      Y = diagonal (fun i => Y i i) := hdiag
      _ = 0 := by simp only [hentry, diagonal_zero]
  simpa only [Y, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one, mul_zero,
    zero_mul] using congrArg (fun T => (U : Mat) * T * (↑U⁻¹ : Mat)) hzero

/-- A regular semisimple point of the real line stabilizer has injective
linear adjoint displacement on the unipotent radical. -/
theorem injective_harrisRealUnipotentAd_displacement_of_isRegularSemisimple
    (p : P) (hreg : IsRegularSemisimple D C (p : G)) :
    Function.Injective (fun X : 𝔫 => X - harrisRealUnipotentAd D C p⁻¹ X) := by
  let L : (𝔫 : Type _) →ₗ[ℝ] (𝔫 : Type _) :=
    LinearMap.id - (harrisRealUnipotentAd D C p⁻¹).toLinearMap
  change Function.Injective L
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro X hX
  have hfix : X = harrisRealUnipotentAd D C p⁻¹ X :=
    sub_eq_zero.mp (show X - harrisRealUnipotentAd D C p⁻¹ X = 0 from hX)
  let x := (X.val : B)
  let u := p.val.val.1
  have hx : x = (↑u⁻¹ : B) * x * (u : B) := by
    have h := congrArg (fun Y : 𝔫 => (Y.val : B)) hfix
    rw [harrisRealUnipotentAd_val] at h
    change x = (↑u⁻¹ : B) * x * (↑(u⁻¹)⁻¹ : B) at h
    simpa only [inv_inv] using h
  have hcomm : x * (u : B) = (u : B) * x := by
    have h := congrArg (fun y => (u : B) * y) hx
    simpa only [← mul_assoc, Units.mul_inv, one_mul] using h.symm
  have hnil : x ^ 3 = 0 := by
    simpa only [pow_succ, pow_zero, one_mul, x] using
      harrisRealWittPositive_triple_eq_zero D C X X X
  apply Subtype.ext
  apply Subtype.ext
  change x = 0
  apply (D.realMatrixEquiv C).injective
  funext τ
  let f : B →ₐ[ℝ] Mat :=
    (Pi.evalAlgHom ℝ (fun _ : E →+* ℝ => Mat) τ).comp (D.realMatrixEquiv C).toAlgHom
  have hf : f (u : B) = pointMatrices D C (p : G) τ := rfl
  have hcomm' : Commute (f x) (pointMatrices D C (p : G) τ) := by
    change f x * pointMatrices D C (p : G) τ = pointMatrices D C (p : G) τ * f x
    simpa only [map_mul, hf] using congrArg f hcomm
  have hnil' : f x ^ 3 = 0 := by
    simpa only [map_pow, map_zero] using congrArg f hnil
  change f x = f 0
  rw [map_zero]
  exact eq_zero_of_cube_zero_of_commute (hreg τ) (hreg.isSemisimple D C τ) hcomm' hnil'

end Langlands.Shimura.KottwitzReal
