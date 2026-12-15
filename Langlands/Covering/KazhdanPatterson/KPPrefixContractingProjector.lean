import Langlands.Covering.KazhdanPatterson.KPContractingCentralMatching
import Langlands.Covering.KazhdanPatterson.KPCartanLattice

/-! # The contracting projector for a maximal Jacquet shape -/

noncomputable section
namespace Langlands.KazhdanPatterson
open Filter _root_.Topology GeneralLinear
open NormalizedTwoCocycle.Extension (projection sectionMap projection_sectionMap)
open private ofInstancesUniformizer_isUniformizing from
  Langlands.Covering.KazhdanPatterson.KPCartanLattice
attribute [local instance] trivialCoefficientAction

def KPPrefixContractingProjectorStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {r n : ℕ} [NeZero n] (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (i : Fin (r - 1)) (k : ℕ), 0 < k →
    let B := kpMaximalJacquetShape r i
    let t := (kpLeviPrefixUniformizerPower σ B 1).val
    ∃ a : Fin B.length → Fˣ, Function.Injective a ∧ (∀ j, ∃ b : Fˣ, a j = b ^ 2) ∧
      let z := B.blockScalar F a
      projection σ (t ^ (2*k)) = z ^ n ∧
      ∃ e : Matrix (Fin r) (Fin r) F, IsIdempotentElem e ∧ z.val ∈ _root_.Algebra.adjoin F {e} ∧
        (z⁻¹ : GeneralLinear r F).val ∈ _root_.Algebra.adjoin F {e} ∧
        Tendsto (fun j : ℕ => (z.val ^ n) ^ j) atTop (𝓝 e)

set_option maxHeartbeats 800000 in
theorem kpPrefixContractingProjector : KPPrefixContractingProjectorStatement := by
  intro F _ _ _ _ r n _ σ i k hk B t
  let p := (LocalFieldData.ofInstances F).uniformizerUnit
  let d : Fˣ → Fin B.length → Fˣ := fun b j => if j.val < 1 then b else 1
  have hd (b : Fˣ) (m : ℕ) : d b ^ m = d (b ^ m) := by
    funext j
    simp [d]
  let q := p ^ (2*k)
  have hq : ValuativeRel.valuation F (q : F) < 1 := by
    rw [show (q : F) = (p : F) ^ (2*k) from Units.val_pow_eq_pow_val _ _, map_pow]
    exact pow_lt_one₀ zero_le (ofInstancesUniformizer_isUniformizing (F := F)).1 (by positivity)
  refine ⟨d q, ?_, ?_, ?_⟩
  · have hs : StrictMono (fun j => ValuativeRel.valuation F (d q j : F)) := by
      intro x y h
      have hy : y.val < 2 := y.isLt
      have hxy : x.val < y.val := h
      simpa [d, show x.val = 0 by omega, show y.val ≠ 0 by omega] using hq
    exact fun x y h => hs.injective (by rw [h])
  · intro j
    refine ⟨d p j ^ k, ?_⟩
    rw [← pow_mul, Nat.mul_comm k 2, ← Pi.pow_apply, hd]
  intro z
  constructor
  · change projection σ (((sectionMap σ (B.blockScalar F (d p))) ^ n) ^ (2*k)) = _
    rw [map_pow, map_pow, projection_sectionMap, ← pow_mul, Nat.mul_comm n,
      pow_mul, ← map_pow, hd]
  let s := fun j : Fin r => (B.indexEquiv.symm j).1.val < 1
  let e := Matrix.diagonal fun j => if s j then (0 : F) else 1
  have he (b : Fˣ) : (B.blockScalar F (d b)).val = e + (b : F) • (1 - e) := by
    rw [B.coe_blockScalar]
    ext x y
    by_cases hxy : x = y
    · subst y
      by_cases hx : (B.indexEquiv.symm x).1.val = 0 <;> simp [e, s, d, hx]
    · simp [e, Matrix.diagonal_apply_ne _ hxy, Matrix.one_apply_ne hxy]
  let A := _root_.Algebra.adjoin F {e}
  have hm (b : Fˣ) : (B.blockScalar F (d b)).val ∈ A := by
    have h : e ∈ A := _root_.Algebra.subset_adjoin (Set.mem_singleton _)
    rw [he]
    exact A.add_mem h (A.smul_mem (A.sub_mem A.one_mem h) (b : F))
  refine ⟨e, ?_, hm q, ?_, ?_⟩
  · change e * e = e
    unfold e
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext j
    split <;> simp
  · change ((B.blockScalar F (d q))⁻¹).val ∈ A
    rw [← map_inv, show (d q)⁻¹ = d q⁻¹ from by
      funext j; by_cases h : j.val = 0 <;> simp [d, h]]
    exact hm _
  · have ht : Tendsto (fun j : ℕ => (((q ^ n) ^ j : Fˣ) : F)) atTop (𝓝 0) := by
      let := IsTopologicalAddGroup.rightUniformSpace F
      have := isUniformAddGroup_of_addCommGroup (G := F)
      simp only [Units.val_pow_eq_pow_val]
      apply Valued.tendsto_zero_pow_of_v_lt_one
      rw [IsValuativeTopology.v_eq_valuation, map_pow]
      exact pow_lt_one₀ zero_le hq (NeZero.ne n)
    have hh := (tendsto_const_nhds (x := e)).add (ht.smul (tendsto_const_nhds (x := 1 - e)))
    rw [zero_smul, add_zero] at hh
    refine hh.congr' (Eventually.of_forall fun j => ?_)
    dsimp only [z]
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← map_pow, ← map_pow, hd, hd, he]

end Langlands.KazhdanPatterson
