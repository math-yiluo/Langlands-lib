import Langlands.Endoscopy.Generic.LongStringSection
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Langlands.BaseChange.FiniteAlgebraUnits
import Langlands.HarmonicAnalysis.LinearHaarScaling

/-! # Intertwining a long string and moving its complementary kernel -/

noncomputable section
open scoped Topology _root_.Matrix
namespace Langlands.Endoscopy.Generic
open Module Filter _root_.Matrix HarmonicAnalysis
namespace LongStringSection
variable {F ι : Type} [Field F] [Fintype ι] [DecidableEq ι] {n : ℕ}
local notation "M" => Matrix ι ι F

/-- An endomorphism killed by a power below the dimension has a kernel of dimension
at least two: with a kernel of dimension at most one, each power lowers the rank by
at most one. -/
private theorem large_kernel {V : Type} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (f : Module.End F V) (k : ℕ) (hk : k < finrank F V) (h : f ^ k = 0) :
    1 < finrank F (LinearMap.ker f) := by
  by_contra! hsmall
  have bound (r : ℕ) : finrank F V ≤ finrank F (LinearMap.range (f ^ r)) + r := by
    induction r with
    | zero => rw [pow_zero, Module.End.one_eq_id, LinearMap.range_id, finrank_top, add_zero]
    | succ r ih =>
      let R := LinearMap.range (f ^ r)
      have hker : finrank F (LinearMap.ker (f.domRestrict R)) ≤ 1 := by
        rw [LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq R]
        exact (Submodule.finrank_mono (Submodule.map_comap_le _ _)).trans hsmall
      have hd := (f.domRestrict R).finrank_range_add_finrank_ker
      rw [LinearMap.range_domRestrict] at hd
      have hr : LinearMap.range (f ^ (r + 1)) = R.map f := by
        rw [pow_succ', Module.End.mul_eq_comp, LinearMap.range_comp]
      rw [hr]
      change finrank F V ≤ finrank F R + r at ih
      omega
  have he := bound k
  rw [h, LinearMap.range_zero, finrank_bot] at he
  omega

/-- A vector not killed by `X ^ (d-1)` generates a string of `d` independent vectors. -/
private theorem chain {X : M} {d : ℕ} (he : X ^ d = 0) (hne : X ^ (d - 1) ≠ 0) :
    ∃ v : ι → F, LinearIndependent F (fun i : Fin d => X ^ i.val *ᵥ v) := by
  obtain ⟨v,hv⟩ : ∃ v : ι → F, X ^ (d - 1) *ᵥ v ≠ 0 := by
    by_contra! hz
    apply hne
    ext i j
    simpa using congrFun (hz (Pi.single j 1)) i
  refine ⟨v, Fintype.linearIndependent_iff.mpr ?_⟩
  intro c hc j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have hh := congrArg (fun z => X ^ (d - 1 - j.val) *ᵥ z) hc
    simp only [mulVec_sum, mulVec_smul, mulVec_mulVec, ← pow_add, mulVec_zero] at hh
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)] at hh
    · rw [show d - 1 - j.val + j.val = d - 1 by omega] at hh
      exact (smul_eq_zero.mp hh).resolve_right hv
    · intro i _ hi
      rcases lt_or_gt_of_ne hi with hl|hl
      · rw [ih i hl, zero_smul]
      · rw [pow_eq_zero_of_le (show d ≤ d - 1 - j.val + i.val by omega) he,
          Matrix.zero_mulVec, smul_zero]

private theorem upper (hd : Fintype.card ι ≤ n+2) {Y : M} (h : Y ^ (n+1) = 0) :
    Y.rank ≤ n := by
  change finrank F (LinearMap.range Y.mulVecLin) ≤ n
  have he := Y.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi] at he
  by_cases hle : Fintype.card ι ≤ n
  · omega
  have hp : Y.mulVecLin ^ (n+1) = 0 := by
    change (Matrix.toLinAlgEquiv' Y) ^ (n+1) = 0
    rw [← map_pow,h,map_zero]
  by_cases hl : n + 1 < Fintype.card ι
  · have hk := large_kernel _ _ (by rw [finrank_pi]; exact hl) hp
    omega
  have hk : 0 < finrank F (LinearMap.ker Y.mulVecLin) := by
    by_contra! hz
    have hi := LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega :
        finrank F (LinearMap.ker Y.mulVecLin) = 0))
    have ht := hi.iterate (n+1)
    rw [← Module.End.coe_pow, hp] at ht
    let : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    exact zero_ne_one (ht (a₁ := 0) (a₂ := 1) rfl)
  omega

private def series (A Y X : M) : ℕ → M
  | 0 => A
  | k+1 => Y * series A Y X k + A * X ^ (k+1)

private theorem telescope (A Y X : M) (k : ℕ) :
    Y * series A Y X k + A * X ^ (k+1) = series A Y X k * X + Y ^ (k+1) * A := by
  induction k with
  | zero => simp [series,add_comm]
  | succ k ih =>
    rw [series]
    nth_rw 1 [ih]
    rw [mul_add, add_mul, mul_assoc A, ← pow_succ, ← mul_assoc Y (Y ^ (k+1)),
      ← pow_succ', mul_assoc Y, add_right_comm]

private theorem generate {X : M} {v : ι → F}
    (hi : LinearIndependent F (fun i : Fin (n+1) => X ^ i.val *ᵥ v)) :
    ∃ A : M, series A X X n *ᵥ v = v := by
  obtain ⟨f,hf,he⟩ := LinearMap.exists_extend_of_notMem 0 (hi.notMem_span (Fin.last n)) v
  let A := LinearMap.toMatrix' f
  have ha (i : ℕ) (hi' : i < n) : A *ᵥ (X ^ i *ᵥ v) = 0 := by
    let j : Fin (n+1) := ⟨i, by omega⟩
    have hm := Submodule.subset_span (R := F) (Set.mem_image_of_mem
      (fun i : Fin (n+1) => X ^ i.val *ᵥ v) (show j ∈ ({Fin.last n}ᶜ : Set (Fin (n+1))) from
        fun e => hi'.ne (congrArg Fin.val e)))
    rw [show A = LinearMap.toMatrix' f from rfl, LinearMap.toMatrix'_mulVec]
    exact LinearMap.congr_fun hf ⟨_,hm⟩
  have hz (k : ℕ) (hk : k < n) : series A X X k *ᵥ v = 0 := by
    induction k with
    | zero => simpa [series] using ha 0 hk
    | succ k ih =>
      rw [series,add_mulVec,← mulVec_mulVec,ih (by omega),mulVec_zero,zero_add,← mulVec_mulVec]
      exact ha _ hk
  refine ⟨A,?_⟩
  have ht : A *ᵥ (X ^ n *ᵥ v) = v := by
    rw [show A = LinearMap.toMatrix' f from rfl, LinearMap.toMatrix'_mulVec]
    exact he
  cases n with
  | zero => simpa [series] using ht
  | succ k =>
    rw [series,add_mulVec,← mulVec_mulVec,hz k (by omega),mulVec_zero,zero_add,← mulVec_mulVec,ht]

private theorem full_image {X : M} {v : ι → F} (hd : Fintype.card ι ≤ n+2)
    (hx : X ^ (n+1) = 0) (hi : LinearIndependent F (fun i : Fin (n+1) => X ^ i.val *ᵥ v)) :
    X.rank = n ∧ LinearMap.range X.mulVecLin =
      Submodule.span F (Set.range (fun i : Fin n => X ^ (i.val+1) *ᵥ v)) := by
  let s := fun i : Fin n => X ^ (i.val+1) *ᵥ v
  have hh : LinearIndependent F s := hi.comp Fin.succ (Fin.succ_injective _)
  have hs : Submodule.span F (Set.range s) ≤ LinearMap.range X.mulVecLin := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨X ^ i.val *ᵥ v, by simp [s, mulVec_mulVec, pow_succ']⟩
  have he : finrank F (Submodule.span F (Set.range s)) = n := by
    rw [finrank_span_eq_card hh, Fintype.card_fin]
  have h : X.rank = n := le_antisymm (upper hd hx) (he ▸ Submodule.finrank_mono hs)
  exact ⟨h, (Submodule.eq_of_le_of_finrank_eq hs (he.trans h.symm)).symm⟩

private theorem intertwine (A : M) {X Y : M} (hx : X ^ (n+1) = 0) (hy : Y ^ (n+1) = 0) :
    Y * series A Y X n = series A Y X n * X := by
  simpa only [hx,hy,mul_zero,zero_mul,add_zero] using telescope A Y X n

private theorem initial {X : M} (hd : Fintype.card ι ≤ n+2)
    (hx : X ^ (n+1) = 0) (hn : X ^ n ≠ 0) :
    ∃ A T : M, X.rank = n ∧ X * series A X X n = X ∧ X * T * X = X := by
  obtain ⟨v,hi⟩ := chain hx hn
  obtain ⟨A,ha⟩ := generate hi
  obtain ⟨hr,hs⟩ := full_image hd hx hi
  let S := series A X X n
  have hc : Commute S X := (intertwine A hx hx).symm
  have h : LinearMap.range X.mulVecLin ≤ LinearMap.ker (S.mulVecLin - LinearMap.id) := by
    rw [hs]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change S *ᵥ (X ^ (i.val+1) *ᵥ v) - (X ^ (i.val+1) *ᵥ v) = 0
    rw [mulVec_mulVec,(hc.pow_right _).eq,← mulVec_mulVec,show S *ᵥ v = v from ha,sub_self]
  have he : S * X = X := by
    apply Matrix.mulVec_injective
    funext w
    rw [← mulVec_mulVec]
    exact sub_eq_zero.mp (h (show X *ᵥ w ∈ LinearMap.range X.mulVecLin from ⟨w,rfl⟩))
  refine ⟨A,series A X X (n-1),hr,hc.symm.eq.trans he,?_⟩
  cases n with
  | zero => simp [show X = 0 by simpa using hx]
  | succ k =>
    change (X * series A X X k + A * X ^ (k+1)) * X = X at he
    rw [add_mul, mul_assoc A, ← pow_succ, hx, mul_zero, add_zero] at he
    exact he

private theorem correction (X Y T : M) (R : Mˣ) (hr : Y.rank ≤ X.rank)
    (ht : X * T * X = X) (he : R.val = 1 + (Y-X)*T) :
    Y * (1 - T * (R⁻¹).val * Y) = 0 := by
  have hx : R.val * X = Y * T * X := by
    rw [he,add_mul,one_mul,sub_mul,sub_mul,ht,add_sub_cancel]
  have eq : LinearMap.range (R.val * X).mulVecLin = LinearMap.range Y.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_le
    · rw [hx, mul_assoc, mulVecLin_mul]
      exact LinearMap.range_comp_le_range _ _
    · change Y.rank ≤ (R.val * X).rank
      exact hr.trans (by simpa only [← mul_assoc,Units.inv_mul,one_mul] using
        Matrix.rank_mul_le_right (R⁻¹).val (R.val * X))
  rw [mul_sub, mul_one, sub_eq_zero, ← mul_assoc, ← mul_assoc]
  symm
  apply Matrix.mulVec_injective
  funext w
  rw [← mulVec_mulVec]
  obtain ⟨v,hv⟩ := show Y *ᵥ w ∈ LinearMap.range (R.val * X).mulVecLin by
    rw [eq]; exact ⟨w,rfl⟩
  change (R.val * X) *ᵥ v = Y *ᵥ w at hv
  rw [← hv, mulVec_mulVec, mul_assoc _ (R⁻¹).val, ← mul_assoc (R⁻¹).val, Units.inv_mul,
    one_mul, hx]

variable [TopologicalSpace F] [IsTopologicalDivisionRing F]

private theorem continuous_series (A X : M) (k : ℕ) :
    Continuous fun Y => series A Y X k := by
  induction k with
  | zero => exact continuous_const
  | succ k ih => exact (continuous_id.mul ih).add continuous_const

end LongStringSection
open LongStringSection

theorem longStringSection : LongStringSectionStatement := by
  intro F _ _ _ _ ι _ _ n X hd hx hn
  let : IsModuleTopology F (Matrix ι ι F) := isModuleTopology_matrix F _ _
  obtain ⟨A,T,hr,hs,ht⟩ := initial hd hx hn
  have hl : Tendsto (fun Y => 1 + (Y-X)*T) (𝓝 X) (𝓝 (1 : Matrix ι ι F)) := by
    simpa only [id_eq,sub_self,zero_mul,add_zero] using
      (tendsto_const_nhds (x := (1 : Matrix ι ι F))).add
        (((continuous_id.tendsto X).sub
          (tendsto_const_nhds (x := X))).mul (tendsto_const_nhds (x := T)))
  obtain ⟨R,hR,hR'⟩ := BaseChange.finiteAlgebra_exists_tendsto_unit
    (F := F) (a := (1 : (Matrix ι ι F)ˣ)) hl
  let B := 1 - series A X X n
  have hb : X * B = 0 := by rw [show B = 1 - series A X X n from rfl, mul_sub,mul_one,hs,sub_self]
  have he : series A X X n + B = 1 := add_sub_cancel _ _
  refine ⟨fun Y => series A Y X n + (1 - T * ((R Y)⁻¹).val * Y) * B, ?_, ?_⟩
  · have hi := (Units.continuous_val.tendsto _).comp hR.inv
    have hc := ((continuous_series A X n).tendsto X).add
      (((tendsto_const_nhds (x := (1 : Matrix ι ι F))).sub
        (((tendsto_const_nhds (x := T)).mul hi).mul
          (continuous_id.tendsto X))).mul (tendsto_const_nhds (x := B)))
    simpa only [Function.comp_apply, id_eq, inv_one, Units.val_one, mul_one, sub_mul,
      one_mul, mul_assoc T X B, hb, mul_zero, sub_zero, he] using! hc
  · filter_upwards [hR'] with Y hY hy
    have h := correction X Y T (R Y) ((upper hd hy).trans_eq hr.symm) ht hY
    have hb' : B * X = 0 := by
      change (1 - series A X X n) * X = 0
      rw [sub_mul,one_mul,← intertwine A hx hx,hs,sub_self]
    rw [mul_add, ← mul_assoc, h, zero_mul, add_zero, add_mul,
      mul_assoc _ B X, hb', mul_zero, add_zero, intertwine A hx hy]

end Langlands.Endoscopy.Generic
