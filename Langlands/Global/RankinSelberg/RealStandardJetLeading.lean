import Langlands.Global.RankinSelberg.RealReciprocalStandardJets

/-! # The special operator and positive-degree jets -/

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

private theorem jetMap_zero {E F : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [ContinuousAdd F]
    (T : ℕ → E →L[ℂ] F) (x : Fin (m + 1) → E) : jetMap (m + 1) T x 0 = T 0 (x 0) := by
  rw [jetMap_apply, Finset.sum_eq_single (0 : Fin (m + 1))]
  · simp only [le_refl, ↓reduceIte, Nat.sub_self]
  · intro i _ hi
    have hn : ¬ i.val ≤ (0 : Fin (m + 1)).val := by
      intro h
      exact hi (Fin.ext (Nat.eq_zero_of_le_zero h))
    exact ite_eq_right hn
  · simp only [Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff]

namespace MarkedExponentAction

theorem coefficient_zero_eq (u : MarkedExponentAction r bs) (g : G) : u.coefficients g 0 = (R bs) g := by
  ext v : 1
  apply Subtype.ext
  ext k
  rw [u.exponent]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_mul]

end MarkedExponentAction

variable {u : MarkedExponentAction r bs} {v : MarkedExponentAction r cs}

/-- Projection from a nonempty smooth jet to its degree-zero vector. -/
def leadingJetProjection (e : S (u.representation (m + 1)) ≃L[ℂ] (Fin (m + 1) → D bs)) :
    S (u.representation (m + 1)) →L[ℂ] D bs :=
  (ContinuousLinearMap.proj (0 : Fin (m + 1))).comp e.toContinuousLinearMap

/-- The continuous section supported in degree zero. -/
def leadingJetSection (e : S (u.representation (m + 1)) ≃L[ℂ] (Fin (m + 1) → D bs)) :
    D bs →L[ℂ] S (u.representation (m + 1)) :=
  e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.single ℂ (fun _ : Fin (m + 1) => D bs) 0)

theorem leadingJetSection_rightInverse (e : S (u.representation (m + 1)) ≃L[ℂ] (Fin (m + 1) → D bs)) :
    Function.RightInverse (leadingJetSection e) (leadingJetProjection e) := by
  intro x
  simp only [leadingJetProjection, leadingJetSection, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearMap.single_apply, Pi.single_eq_same]

theorem leadingJetProjection_map_group
    (e : S (u.representation (m + 1)) ≃L[ℂ] (Fin (m + 1) → D bs)) (he : HasJetCoordinates e)
    (g : G) (x : S (u.representation (m + 1))) :
    leadingJetProjection e (DerivativeSmoothVectors.representation I (u.representation (m + 1)) g x) =
      DerivativeSmoothVectors.representation I (R bs) g (leadingJetProjection e x) := by
  apply (derivativeCLM_nil_injective ℝ N (R bs))
  change derivativeCLM I (R bs) [] (e (DerivativeSmoothVectors.representation I (u.representation (m + 1)) g x) 0) =
    (R bs) g (derivativeCLM I (R bs) [] (e x 0))
  rw [he, he]
  change jetMap (m + 1) (u.coefficients g) (derivativeCLM I (u.representation (m + 1)) [] x) 0 = _
  rw [jetMap_zero, u.coefficient_zero_eq]

theorem leadingJetProjection_comp_smoothCoefficientJetMap
    (e : S (u.representation (m + 1)) ≃L[ℂ] (Fin (m + 1) → D bs))
    (e' : S (v.representation (m + 1)) ≃L[ℂ] (Fin (m + 1) → D cs))
    (C : ℕ → D bs →L[ℂ] D cs) :
    (leadingJetProjection e').comp (smoothCoefficientJetMap e e' C) = (C 0).comp (leadingJetProjection e) := by
  ext x : 1
  simp only [leadingJetProjection, smoothCoefficientJetMap, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.proj_apply, ContinuousLinearEquiv.apply_symm_apply,
    jetMap_zero]

/-- The image of the special coefficient is closed precisely when the jet image
plus the subspace of positive-degree jets is closed. -/
def RealStandardJetLeadingStatement (e : S (u.representation (m + 1)) ≃L[ℂ] (Fin (m + 1) → D bs))
    (e' : S (v.representation (m + 1)) ≃L[ℂ] (Fin (m + 1) → D cs))
    (C : ℕ → D bs →L[ℂ] D cs) : Prop :=
  IsClosed (Set.range (C 0)) ↔
    IsClosed (↑((smoothCoefficientJetMap e e' C).toLinearMap.range ⊔
      (leadingJetProjection e').toLinearMap.ker) : Set (S (v.representation (m + 1))))

theorem realStandardJetLeading (e : S (u.representation (m + 1)) ≃L[ℂ] (Fin (m + 1) → D bs))
    (e' : S (v.representation (m + 1)) ≃L[ℂ] (Fin (m + 1) → D cs))
    (C : ℕ → D bs →L[ℂ] D cs) : RealStandardJetLeadingStatement e e' C := by
  have h := isClosed_range_comp_iff_of_rightInverse (smoothCoefficientJetMap e e' C)
    (leadingJetProjection e') (leadingJetSection e') (leadingJetSection_rightInverse e')
  rw [leadingJetProjection_comp_smoothCoefficientJetMap,
    ContinuousLinearMap.coe_comp, (leadingJetSection_rightInverse e).surjective.range_comp] at h
  exact h

end Langlands.Global.RankinSelbergGlobal.RealStandardCompactBanach
