import Langlands.Endoscopy.Generic.SignedDirections
import Langlands.Endoscopy.Tempered.SplitPinnedProof
import Langlands.Endoscopy.Tempered.ExponentialSupportProof
import Langlands.Representation.Whittaker.Iwasawa
import Langlands.HarmonicAnalysis.AdditiveCharacterExists

/-! # Computing the signed principal torus and its character -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Filter NormedSpace GeneralLinear HarmonicAnalysis Whittaker Tempered
open scoped _root_.Topology
universe f e
namespace SignedDirections

variable {F : Type f} [Field F] {E : Type e} [Field E] [Algebra F E] {n : ℕ}

private def weights (n : ℕ) (F : Type f) [Field F] : Fˣ →* (Fin n → Fˣ) where
  toFun t i := t ^ i.val / t ^ i.rev.val
  map_one' := by ext i; simp
  map_mul' t s := by
    funext i
    simp only [Pi.mul_apply, mul_pow, div_mul_div_comm]

private theorem torus (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1) (n : ℕ) :
    ∃ a : Fˣ →* GeneralLinear n E, (∀ t, glTwist σ n hσ (a t) = a t) ∧
      ∀ (t : Fˣ) (X : Matrix (Fin n) (Fin n) E) i j,
        ((a t).val * X * ((a t)⁻¹).val) i j =
          ((t ^ (2 * i.val) / t ^ (2 * j.val) : Fˣ) : F) • X i j := by
  let ρ := Units.map (algebraMap F E).toMonoidHom
  let d : Fˣ →* (Fin n → Eˣ) := {
    toFun := fun t i => ρ (weights n F t i)
    map_one' := by funext i; simp
    map_mul' := by intro s t; funext i; simp }
  let a : Fˣ →* GeneralLinear n E := Iwasawa.diagonalUnits.comp d
  have hd (t : Fˣ) : (a t).val = Matrix.diagonal (fun i => algebraMap F E (weights n F t i : F)) := rfl
  refine ⟨a, ?_, ?_⟩
  · intro t
    apply Units.ext
    ext i j
    rw [glTwist_entry, ← map_inv, hd, hd]
    by_cases h : i = j
    · subst j
      have hrev : weights n F t⁻¹ i.rev = weights n F t i := by
        change t⁻¹ ^ i.rev.val / t⁻¹ ^ i.rev.rev.val = t ^ i.val / t ^ i.rev.val
        rw [Fin.rev_rev, inv_pow, inv_pow, inv_div_inv]
      rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, hrev, σ.commutes,
        ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    · have h' : j.rev ≠ i.rev := fun e => h (Fin.rev_injective e.symm)
      rw [Matrix.diagonal_apply_ne _ h', Matrix.diagonal_apply_ne _ h, map_zero, mul_zero]
  · intro t X i j
    have hw : weights n F t i * weights n F t⁻¹ j = t ^ (2 * i.val) / t ^ (2 * j.val) := by
      rw [map_inv, Pi.inv_apply]
      change t ^ i.val / t ^ i.rev.val * (t ^ j.val / t ^ j.rev.val)⁻¹ = _
      rw [inv_div, div_mul_div_comm, div_eq_div_iff_mul_eq_mul,
        ← pow_add, ← pow_add, ← pow_add, ← pow_add]
      congr 1
      rw [Fin.val_rev, Fin.val_rev]
      omega
    rw [← map_inv, hd, hd, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_right_comm,
      ← map_mul, ← Units.val_mul, hw, Algebra.smul_def]

private theorem factors (a g : GeneralLinear n E) (d : Fin n → Fin n → Fˣ)
    (hd : ∀ i, d i i = 1)
    (ha : ∀ i j, (a * g * a⁻¹) i j = (d i j : F) • g i j) :
    (a * g * a⁻¹ ∈ upperUnipotent n E ↔ g ∈ upperUnipotent n E) ∧
    (a * g * a⁻¹ ∈ lowerTriangularSubgroup n E ↔ g ∈ lowerTriangularSubgroup n E) := by
  have h (i j) : (a * g * a⁻¹) i j = 0 ↔ g i j = 0 := by
    rw [ha, smul_eq_zero, or_iff_right (d i j).ne_zero]
  change (((a * g * a⁻¹).val.IsUpperTriangular ∧ ∀ i, (a * g * a⁻¹) i i = 1) ↔
    (g.val.IsUpperTriangular ∧ ∀ i, g i i = 1)) ∧
    ((∀ i j, i < j → (a * g * a⁻¹) i j = 0) ↔ ∀ i j, i < j → g i j = 0)
  exact ⟨and_congr (forall_congr' fun i => forall_congr' fun j => forall_congr' fun _ => h i j)
    (forall_congr' fun i => by rw [ha, hd, Units.val_one, one_smul]),
    forall_congr' fun i => forall_congr' fun j => forall_congr' fun _ => h i j⟩

end SignedDirections

open SignedDirections in
theorem signedDirections : SignedDirectionsStatement.{f,e} := by
  intro F _ _ _ _ E _ _ _ _ _ _ _ _ σ hσ n ψ G U Q χ θ
  obtain ⟨a,hfix,ha⟩ := torus σ hσ (n+1)
  refine ⟨UpperUnipotent.isClosed, ?_, ?_, fun u => ⟨upperTwist σ hσ (n+1) u,rfl,
    standardCharacter_trace_upperTwist σ hσ ψ u⟩, ?_, a, hfix, ha, ?_⟩
  · change IsClosed {g : G | g.val.IsLowerTriangular}
    exact isClosed_setOfPred_blockTriangular.preimage Units.continuous_val
  · apply IsLocallyConstant.desc _ Units.val _ Units.val_injective
    have heq : Units.val ∘ χ = (ψ.tracePullback (E := E)).complex ∘
        (fun u : U => ∑ i : Fin n, u.val i.castSucc i.succ) :=
      funext (standardCharacter_apply _ n)
    rw [heq]
    apply (isLocallyConstant_of_continuous_addChar _
      (ψ.tracePullback (E := E)).continuous_complex).comp_continuous
    have hc : Continuous (fun u : U => u.val.val) := Units.continuous_val.comp continuous_subtype_val
    exact continuous_finsetSum _ (fun i _ => hc.matrix_elem i.castSucc i.succ)
  · intro g hg
    have hg' := Q.inv_mem hg
    rw [mem_lowerTriangularSubgroup_iff] at hg' ⊢
    intro i j hij
    rw [glTwist_entry, hg' _ _ (Fin.rev_lt_rev.mpr hij), map_zero, mul_zero]
  · obtain ⟨hnil,_,hs⟩ := exponentialSupport E (n+1)
    filter_upwards [hs] with X hX
    intro g hg t z
    have h (i j) : z i j = ((t ^ (2 * i.val) / t ^ (2 * j.val) : Fˣ) : F) • g i j :=
      ha t g.val i j
    obtain ⟨hu,hq⟩ := factors (a t) g (fun i j => t ^ (2*i.val) / t ^ (2*j.val))
      (fun i => div_self' _) h
    have hh := hX.2 g hg
    refine ⟨hu.trans hh.1, hq.trans hh.2, ?_⟩
    intro u hz
    have hx := (hu.trans hh.1).mp (show z ∈ U by rw [hz]; exact u.property)
    have he := hg.trans (hnil _ ⟨n+1, SplitBC.Pinned.upper_nil hx⟩)
    have hsum : (∑ i : Fin n, u.val i.castSucc i.succ) =
        (((t ^ 2)⁻¹ : Fˣ) : F) • (∑ i : Fin n, X i.castSucc i.succ) := by
      rw [Finset.smul_sum, ← hz]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hpow : t ^ (2 * i.castSucc.val) / t ^ (2 * i.succ.val) = (t ^ 2)⁻¹ := by
        rw [Fin.val_castSucc, Fin.val_succ, mul_add, mul_one, pow_add, div_eq_iff_eq_mul]
        simp [mul_left_comm]
      rw [h, hpow, he, SplitBC.Pinned.exp_entry hx _ _ le_rfl,
        Matrix.one_apply_ne i.castSucc_lt_succ.ne, zero_add]
    change Circle.toUnits (ψ (Algebra.trace F E (∑ i : Fin n, u.val i.castSucc i.succ))) = _
    rw [hsum, map_smul, smul_eq_mul]

end Langlands.Endoscopy.Generic
