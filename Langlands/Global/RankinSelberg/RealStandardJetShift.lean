import Langlands.Analysis.CoefficientJetShift
import Langlands.Global.RankinSelberg.RealStandardJetLeading

/-! # Parameter shift on genuine smooth standard jets -/

noncomputable section

open Langlands.Archimedean Langlands.LocalFactor.Archimedean
open scoped Matrix.Norms.Operator TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.RankinSelbergGlobal.RealStandardCompactBanach

open BanachJetActions DerivativeSmoothVectors RealAffineBlockCrossing
open Langlands.Analysis.CoefficientJetMaps HigherJetClosedRange

private local instance (n : ℕ) (ds : List RealBlock) : NormedAddCommGroup (Carrier n ds) :=
  (closureSubmodule (n := n) ds).normedAddCommGroup

private local instance (n : ℕ) (ds : List RealBlock) : NormedSpace ℂ (Carrier n ds) :=
  (closureSubmodule (n := n) ds).normedSpace

variable {r m : ℕ} {bs cs : List (RealBlock × ℂ)}

local notation "N" => r + 1
local notation "I" => matrixModel ℝ N
local notation "G" => Langlands.GeneralLinear N ℝ
local notation:max "R" b:max => RealStandardCompactBanach.representation (n := N) (List.map Prod.fst b)
local notation:max "D" b:max => DerivativeSmoothVectors I (R b)
local notation:max "S" π:max => DerivativeSmoothVectors I π

variable {u : MarkedExponentAction r bs} {v : MarkedExponentAction r cs}

/-- Parameter multiplication transported to the genuine smooth jet carrier. -/
def smoothJetShift (e : S (u.representation m) ≃L[ℂ] (Fin m → D bs)) (d : ℕ) :
    S (u.representation m) →L[ℂ] S (u.representation m) :=
  e.symm.toContinuousLinearMap.comp ((shift m d).comp e.toContinuousLinearMap)

@[simp]
theorem coordinates_smoothJetShift (e : S (u.representation m) ≃L[ℂ] (Fin m → D bs)) (d : ℕ)
    (x : S (u.representation m)) : e (smoothJetShift e d x) = shift m d (e x) :=
  e.apply_symm_apply _

private theorem value_smoothJetShift
    (e : S (u.representation m) ≃L[ℂ] (Fin m → D bs)) (he : HasJetCoordinates e) (d : ℕ)
    (x : S (u.representation m)) :
    derivativeCLM I (u.representation m) [] (smoothJetShift e d x) =
      shift m d (derivativeCLM I (u.representation m) [] x) := by
  funext i
  rw [← he, coordinates_smoothJetShift]
  by_cases h : d ≤ i.val
  · rw [shift_apply_of_le _ i h, shift_apply_of_le _ i h, he]
  · simp only [shift_apply_of_lt _ i (Nat.lt_of_not_ge h), map_zero]

/-- Parameter multiplication intertwines the full real general linear group. -/
def RealStandardJetShiftStatement (e : S (u.representation m) ≃L[ℂ] (Fin m → D bs)) : Prop :=
  HasJetCoordinates e → ∀ d (g : G) (x : S (u.representation m)),
    smoothJetShift e d (DerivativeSmoothVectors.representation I (u.representation m) g x) =
      DerivativeSmoothVectors.representation I (u.representation m) g (smoothJetShift e d x)

theorem realStandardJetShift (e : S (u.representation m) ≃L[ℂ] (Fin m → D bs)) :
    RealStandardJetShiftStatement e := by
  intro he d g x
  apply derivativeCLM_nil_injective ℝ N (u.representation m)
  rw [value_smoothJetShift e he]
  change shift m d (jetMap m (u.coefficients g) (derivativeCLM I (u.representation m) [] x)) =
    jetMap m (u.coefficients g) (derivativeCLM I (u.representation m) [] (smoothJetShift e d x))
  rw [value_smoothJetShift e he]
  exact DFunLike.congr_fun (coefficientJetShift (u.coefficients g) m d).symm _

theorem smoothJetShift_comp_smoothCoefficientJetMap
    (e : S (u.representation m) ≃L[ℂ] (Fin m → D bs))
    (e' : S (v.representation m) ≃L[ℂ] (Fin m → D cs))
    (C : ℕ → D bs →L[ℂ] D cs) (d : ℕ) (x : S (u.representation m)) :
    smoothCoefficientJetMap e e' C (smoothJetShift e d x) =
      smoothJetShift e' d (smoothCoefficientJetMap e e' C x) := by
  apply e'.injective
  simp only [smoothCoefficientJetMap, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, coordinates_smoothJetShift]
  exact DFunLike.congr_fun (coefficientJetShift C m d) _

theorem mem_range_smoothJetShift (e : S (u.representation m) ≃L[ℂ] (Fin m → D bs)) (d : ℕ)
    (x : S (u.representation m)) :
    x ∈ (smoothJetShift e d).toLinearMap.range ↔ e x ∈ Set.range (shift m d) := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨e y, (coordinates_smoothJetShift e d y).symm⟩
  · rintro ⟨y, hy⟩
    refine ⟨e.symm y, e.injective ?_⟩
    rwa [ContinuousLinearMap.coe_coe, coordinates_smoothJetShift, ContinuousLinearEquiv.apply_symm_apply]

theorem isClosed_range_smoothJetShift (e : S (u.representation m) ≃L[ℂ] (Fin m → D bs)) (d : ℕ) :
    IsClosed (Set.range (smoothJetShift e d)) := by
  have he : Set.range (smoothJetShift e d) = e ⁻¹' (Set.range (shift m d)) :=
    Set.ext (mem_range_smoothJetShift e d)
  rw [he]
  exact (isClosed_range_shift m d).preimage e.continuous

theorem isNilpotent_smoothJetShift (e : S (u.representation m) ≃L[ℂ] (Fin m → D bs)) :
    IsNilpotent (smoothJetShift e 1).toLinearMap := by
  have hpow (d : ℕ) : (smoothJetShift e 1).toLinearMap ^ d = (smoothJetShift e d).toLinearMap := by
    induction d with
    | zero =>
      ext x : 1
      apply e.injective
      change e x = e (smoothJetShift e 0 x)
      rw [coordinates_smoothJetShift]
      funext i
      rw [shift_apply_of_le _ i (Nat.zero_le _)]
      congr 1
    | succ d hd =>
      rw [pow_succ, hd]
      ext x : 1
      apply e.injective
      change e (smoothJetShift e d (smoothJetShift e 1 x)) = e (smoothJetShift e (d + 1) x)
      rw [coordinates_smoothJetShift, coordinates_smoothJetShift, coordinates_smoothJetShift]
      exact DFunLike.congr_fun (shift_comp_shift m d 1) _
  refine ⟨m, ?_⟩
  rw [hpow]
  ext x : 1
  apply e.injective
  change e (smoothJetShift e m x) = e 0
  rw [coordinates_smoothJetShift, shift_eq_zero_of_length_le le_rfl, e.map_zero]
  rfl

variable {u₀ : MarkedExponentAction r bs} {v₀ : MarkedExponentAction r cs}

theorem range_smoothJetShift_one_eq_ker_leading
    (e : S (u₀.representation (m + 1)) ≃L[ℂ] (Fin (m + 1) → D bs)) :
    (smoothJetShift e 1).toLinearMap.range = (leadingJetProjection e).toLinearMap.ker := by
  ext x
  rw [mem_range_smoothJetShift, range_shift]
  change (∀ i : Fin (m + 1), i.val < 1 → e x i = 0) ↔ e x 0 = 0
  constructor
  · exact fun h => h 0 (Nat.zero_lt_succ _)
  · intro h i hi
    have e₀ : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp hi))
    simpa only [e₀] using h

/-- The two reciprocal identities give the kernel inclusions for the boundary
map from the quotient by the forward jet image. -/
theorem reciprocalSmoothJet_kernel_inclusions
    (e : S (u₀.representation (m + 1)) ≃L[ℂ] (Fin (m + 1) → D bs))
    (e' : S (v₀.representation (m + 1)) ≃L[ℂ] (Fin (m + 1) → D cs))
    (C : ℕ → D bs →L[ℂ] D cs) (H : ℕ → D cs →L[ℂ] D bs) {k : ℕ} (hk : k ≤ m)
    (hHC : (jetMap (m + 1) H).comp (jetMap (m + 1) C) = shift (m + 1) k)
    (hCH : (jetMap (m + 1) C).comp (jetMap (m + 1) H) = shift (m + 1) k) :
    (smoothCoefficientJetMap e e' C).toLinearMap.ker ≤ (smoothJetShift e 1).toLinearMap.range ∧
      (smoothJetShift e' 1).toLinearMap.ker ≤ (smoothCoefficientJetMap e e' C).toLinearMap.range := by
  constructor
  · intro x hx
    apply (mem_range_smoothJetShift e 1 x).mpr
    apply mem_range_shift_one_of_shift_eq_zero hk
    have he : jetMap (m + 1) C (e x) = 0 := by
      have h := congrArg e' (LinearMap.mem_ker.mp hx)
      rw [e'.map_zero] at h
      simpa only [smoothCoefficientJetMap, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_coe,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] using h
    rw [← hHC, ContinuousLinearMap.comp_apply, he, map_zero]
  · intro y hy
    have he : shift (m + 1) 1 (e' y) = 0 := by
      rw [← coordinates_smoothJetShift, show smoothJetShift e' 1 y = 0 from hy, e'.map_zero]
    obtain ⟨z, hz⟩ := mem_range_shift_of_shift_one_eq_zero hk _ he
    refine ⟨e.symm (jetMap (m + 1) H z), e'.injective ?_⟩
    simp only [smoothCoefficientJetMap, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
    exact (DFunLike.congr_fun hCH z).trans hz

end Langlands.Global.RankinSelbergGlobal.RealStandardCompactBanach
