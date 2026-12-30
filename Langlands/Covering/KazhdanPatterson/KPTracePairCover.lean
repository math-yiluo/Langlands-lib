import Langlands.Covering.KazhdanPatterson.KPTracePairSpin
import Langlands.Covering.KazhdanPatterson.KPTraceSplitSquare
import Langlands.Covering.KazhdanPatterson.KPTraceSpinConjugation
import Langlands.Covering.KazhdanPatterson.KPLeviDiagonalLifts

/-! # The sign of the section on the last two coordinates -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
namespace Langlands.KazhdanPatterson
open GeneralLinear KTheory KPArchRadial
open GeneralLinear.Iwasawa (diagonalUnits diagonalUnits_val)
open Langlands.Covering.CentralCover
open Langlands.Global.RankinSelbergGlobal.RealIwasawa
open NormalizedTwoCocycle.Extension (projection inl sectionMap)
open scoped Classical Matrix.Norms.Operator unitInterval
attribute [local instance] trivialCoefficientAction realSpinKPTopology realSpinKP_isTopologicalGroup

variable {k : ℕ} [NeZero k] (c : ℤ)
local notation "B" => realPairShape k
local notation "Y" => GeneralLinear k ℝ
local notation "V" => GeneralLinear 2 ℝ
local notation "R" => realPairRestriction k
local notation "τ" => (realSpinKPCocycle (k+2) c)
local notation "E" => (τ).Extension
local notation "D" => realSpinKPModel (k+2) c
local notation "P" => CoverPullback (D).proj (R).i
local notation "C₂" => (R).pullback (D)
local notation "J" => coverPullbackToAmbient (D).proj (R).i
local notation "S" => kpSignRootOfUnity (F := ℝ) (by decide : Even 2)
local notation "H" => realQuadraticHilbertSymbol

theorem realPairBlock_comm (t : Y) (w : V) :
    Commute (realPairBlock t 1) (realPairBlock (1 : Y) w) := by
  simp only [Commute, SemiconjBy, ← realPairBlock_mul, one_mul, mul_one]

theorem proj_realPairAmbient (e : P) : projection τ (J e) = realPairBlock (1 : Y) ((C₂).proj e) := by
  rw [← realSpinKPModel_proj]
  rw [RealSpinRestriction.proj_toAmbient, realPairRestriction_apply]

theorem realSignedSquare_commute_pair (s : ℤˣ) (t : Y) (e : P) :
    Commute (realSignedSquare c s (realPairBlock t 1)) (J e) := by
  have he := realSignedSquare_conj c s (J e) (realPairBlock t 1)
  rw [proj_realPairAmbient, ← (realPairBlock_comm t _).eq, mul_inv_cancel_right] at he
  exact (eq_mul_inv_iff_mul_eq.mp he)

private theorem commute_positive_pair {t : Y} {g : E} (hg : projection τ g = realPairBlock t 1)
    (e : P) (he : e ∈ (C₂).positive) : Commute g (J e) := by
  have hJ : Continuous J := continuous_coverPullbackToAmbient _ _
  have aux {X : Type} [TopologicalSpace X] [PreconnectedSpace X]
      (f : X → P) (hf : Continuous f) (x₀ : X) (h₀ : f x₀ = 1) (x : X) :
      Commute g (J (f x)) := by
    have h : (fun x => g * J (f x)) = fun x => J (f x) * g := by
      refine (realSpinKP_isCoveringMap (k+2) c).eq_of_comp_eq
        (continuous_const.mul (hJ.comp hf)) ((hJ.comp hf).mul continuous_const) ?_ x₀ ?_
      · funext a
        simp only [Function.comp_apply, map_mul, hg, proj_realPairAmbient]
        exact (realPairBlock_comm t _).eq
      · simp [h₀]
    exact congrFun h x
  obtain ⟨x,s,rfl⟩ := (C₂).exists_lift_mul_spin e he
  let : ContractibleSpace ((Fin 2 → ℝ) × upperUnipotent 2 ℝ) :=
    ((Homeomorph.refl (Fin 2 → ℝ)).prodCongr (upperEntryCoordinates 2 (K := ℝ))).contractibleSpace
  obtain ⟨p,a,h₀,rfl⟩ := exists_realSpin_path s
  rw [map_mul J, map_mul (C₂).j, map_mul J]
  refine (aux (C₂).lift (C₂).continuous_lift (0,1) (C₂).lift_one x).mul_right ?_
  refine (aux ((C₂).j ∘ p) ((C₂).continuous_j.comp p.continuous) 0 (by simp [h₀]) 1).mul_right ?_
  have hk : J ((C₂).j (realCliffordSpinScalar 2 a)) ∈ (D).proj.ker := by
    rw [MonoidHom.mem_ker, RealSpinRestriction.proj_toAmbient]
    have h : (C₂).proj ((C₂).j (realCliffordSpinScalar 2 a)) = 1 := by
      apply Units.ext
      rw [RealSpinCover.proj_j, realSpinProjection_scalar]
      rfl
    rw [h, map_one]
  exact Subgroup.mem_center_iff.mp ((D).central hk) g

private theorem realPair_neg_diag : ∃ a : Fin (k+2) → ℝˣ,
    diagonalUnits a = realPairBlock (1 : Y) (-1) ∧ kpTraceSplitSign a = -1 ∧
    ∀ i, a i * a i = 1 := by
  let a := fun i : Fin (k+2) => if i.val < k then (1 : ℝˣ) else -1
  refine ⟨a,?_,?_,fun i => by simp only [a]; split <;> simp⟩
  · rw [← leviEmbedding_restrict_diagonal B, realPairBlock]
    apply congrArg ((B).leviEmbedding ℝ)
    funext i
    change Fin 2 at i
    fin_cases i
    · change diagonalUnits (fun i : Fin k => a ((B).index (0 : Fin 2) i)) = (1 : Y)
      have h : (fun i : Fin k => a ((B).index (0 : Fin 2) i)) = 1 := by
        funext i
        rw [realPair_index_zero]
        exact ite_eq_left i.isLt
      rw [h,map_one]
    · change diagonalUnits (fun i : Fin 2 => a ((B).index (1 : Fin 2) i)) = (-1 : V)
      have h : (fun i : Fin 2 => a ((B).index (1 : Fin 2) i)) = ![-1,-1] := by
        funext i
        rw [realPair_index_one]
        fin_cases i <;> simp [a]
      rw [h]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [diagonalUnits_val]
  · let p : KPIndexPair (k+2) := ⟨(⟨k,by omega⟩,⟨k+1,by omega⟩), by
      change k < k + 1; omega⟩
    have hn (i) : (a i : ℝ) < 0 ↔ k ≤ i.val := by
      by_cases hi : i.val < k
      · simp [a,hi,not_le.mpr hi]
      · simp [a,hi,le_of_not_gt hi]
    unfold kpTraceSplitSign
    rw [Finset.prod_eq_single p]
    · simp [hn, p]
    · intro q _ hq
      refine ite_eq_right fun h => hq ?_
      have h₁ := (hn _).mp h.1
      have h₂ := (hn _).mp h.2
      have h₃ := q.property
      apply Subtype.ext
      apply Prod.ext <;> apply Fin.ext <;> simp only [p] <;> omega
    · simp

private theorem realPair_neg_square (z : P) (hz : (C₂).proj z = -1) :
    J z ^ 2 = inl τ (S (-1)) := by
  obtain ⟨a,ha,hs,h₂⟩ := realPair_neg_diag (k := k)
  have he : projection τ (J z) = diagonalUnits a := by rw [proj_realPairAmbient, hz, ha]
  have hd : (∏ i, a i) = 1 := by
    rw [← diagonalDeterminant_apply, ← determinant_diagonalUnits, ha]
    apply Units.ext
    change (realPairBlock (1 : Y) (-1)).val.det = (1 : ℝ)
    rw [det_realPairBlock_right, Units.val_neg, Units.val_one, Matrix.det_neg]
    simp
  rw [pow_eq_kpNthPowerLift τ (n := 2) (fun b => Subtype.ext b.property), he,
    ← projection_realSpinDiagonalLift c a,
    ← pow_eq_kpNthPowerLift τ (n := 2) (fun b => Subtype.ext b.property),
    realSpinDiagonalLift_sq _ _ h₂, kpTraceSplitSign_torusPairing, hd, hs]
  simp

private theorem realPair_principal (polarSec : PolarSection (C₂).proj) (e : P)
    (hd : 0 < ((C₂).proj e).val.det) (ht : ((C₂).proj e).val.trace ≠ 0) :
    J (polarSec.lift ((C₂).proj e ^ 2)) = inl τ (S (realSpinSignTwo ((C₂).proj e))) * J e ^ 2 := by
  obtain ⟨z,hz⟩ := (C₂).surjective (-1)
  obtain ⟨d,hd'⟩ := (C₂).surjective axisFlip
  have h₂ : ∀ a : (C₂).proj.ker, a.val ^ 2 = 1 := by
    intro a
    have ha := MonoidHom.mem_ker.mp a.property
    have hJ : J a.val ∈ (projection τ).ker := by
      rw [MonoidHom.mem_ker, ← realSpinKPModel_proj, RealSpinRestriction.proj_toAmbient, ha,
        map_one]
    have hj : J a.val ^ 2 = 1 := (τ).ker_projection_pow 2 (fun b => Subtype.ext b.property) _ hJ
    apply Subtype.ext
    apply Prod.ext
    · exact (map_pow J a.val 2).trans hj
    · have ha' : coverPullbackProjection (D).proj (R).i a.val = 1 :=
        (congrArg (fun f : P →* V => f a.val) ((R).pullback_proj D).symm).trans ha
      change coverPullbackProjection (D).proj (R).i (a.val ^ 2) = 1
      rw [map_pow, ha', one_pow]
  rw [polarSec.lift_square_sign (C₂).covering (C₂).surjective (C₂).central h₂ z d hz hd' e ht,
    map_mul, map_pow, polarSign, ite_eq_right hd.not_gt, realSpinSignTwo]
  by_cases h : ((C₂).proj e).val.trace < 0
  · rw [ite_eq_left h, ite_eq_left ⟨hd,h⟩, map_pow, realPair_neg_square c z hz]
  · simp [h]

theorem realSignedSquare_pair_principal (polarSec : PolarSection (C₂).proj) (s : ℤˣ) (t : Y)
    (w : V) (hd : 0 < w.val.det) (ht : w.val.trace ≠ 0) :
    realSignedSquare c (s * realSpinSignTwo w) (realPairBlock t w) =
    realSignedSquare c s (realPairBlock t 1) * J (polarSec.lift (w ^ 2)) := by
  obtain ⟨e,rfl⟩ := (C₂).surjective w
  let g := sectionMap τ (realPairBlock t 1)
  have hg : projection τ g = realPairBlock t 1 := rfl
  have hp : projection τ (g * J e) = realPairBlock t ((C₂).proj e) := by
    rw [map_mul,hg,proj_realPairAmbient,← realPairBlock_mul,mul_one,one_mul]
  have hm := commute_positive_pair c hg e hd
  have he : H (determinant (realPairBlock t ((C₂).proj e))) (determinant (realPairBlock t ((C₂).proj e))) =
      H (determinant (realPairBlock t 1)) (determinant (realPairBlock t 1)) := by
    have ha : (determinant (realPairBlock t ((C₂).proj e)) : ℝ) =
        (determinant (realPairBlock t 1) : ℝ) * ((C₂).proj e).val.det := by
      change (realPairBlock t ((C₂).proj e)).val.det = (realPairBlock t 1).val.det * _
      rw [← hp, map_mul, hg, proj_realPairAmbient, Units.val_mul, Matrix.det_mul,
        det_realPairBlock_right]
    rw [realQuadraticHilbertSymbol_apply, realQuadraticHilbertSymbol_apply, ha]
    have hn (x : ℝ) : x * ((C₂).proj e).val.det < 0 ↔ x < 0 := by
      simpa only [zero_mul] using (mul_lt_mul_iff_left₀ hd (b := x) (c := 0))
    simp only [hn]
  have h₁ := pow_eq_kpNthPowerLift τ (n := 2) (fun b => Subtype.ext b.property) g
  have h₂ := pow_eq_kpNthPowerLift τ (n := 2) (fun b => Subtype.ext b.property) (g * J e)
  rw [hg] at h₁
  rw [hp, hm.mul_pow] at h₂
  rw [realSignedSquare, realSignedSquare, he, ← h₁, ← h₂, realPair_principal c polarSec e hd ht,
    map_mul S, map_mul (inl τ)]
  have hc := Subgroup.mem_center_iff.mp
    (CentralTwoCocycle.inl_mem_center τ (S (realSpinSignTwo ((C₂).proj e)))) (g ^ 2)
  simp only [mul_assoc]
  rw [← mul_assoc (g ^ 2), hc, mul_assoc]

end Langlands.KazhdanPatterson
