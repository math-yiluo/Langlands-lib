import Langlands.Endoscopy.GenericIntertwining.LeviRootMatrices
import Mathlib.Data.Fin.Tuple.Sort

/-! # Triangular conjugation and the diagonal weights -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open LiftScalar
open scoped Classical

universe t u v

namespace LeviRoot

variable {n : ℕ} {T : Type t} [AddCommGroup T] {Y : Type u} [AddCommGroup Y] [Module ℂ Y]
  {τ : T →+ Additive ℂˣ} {s : Finset T} {B : Module.Basis ↥s ℂ Y}
  {ξ : Fin n → T} {read : Y →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ}
  {U : Matrix.GeneralLinearGroup (Fin n) ℂ}

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- Largest row minus column among nonzero entries. -/
private def top (X : Mat n) (p : Fin n × Fin n) : Prop :=
  X p.1 p.2 ≠ 0 ∧ ∀ i k, X i k ≠ 0 → (i.val : ℤ) - k.val ≤ (p.1.val : ℤ) - p.2.val

private theorem exists_top (X : Mat n) (hX : X ≠ 0) : ∃ p, top X p := by
  let S := Finset.univ.filter fun p : Fin n × Fin n => X p.1 p.2 ≠ 0
  have hs : S.Nonempty := by
    by_contra h
    apply hX
    ext i k
    by_contra he
    exact h ⟨(i,k), Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩
  obtain ⟨p,hp,hm⟩ := Finset.exists_max_image S (fun p => (p.1.val : ℤ) - p.2.val) hs
  exact ⟨p, (Finset.mem_filter.mp hp).2, fun i k hik => hm (i,k)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hik⟩)⟩

private theorem leading_entry {X V W : Mat n} (hV : V.IsUpperTriangular)
    (hW : W.IsUpperTriangular) (i k : Fin n)
    (h : ∀ r s, X r s ≠ 0 → (r.val : ℤ) - s.val ≤ (i.val : ℤ) - k.val) :
    (V * X * W) i k = V i i * X i k * W k k := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single k, Matrix.mul_apply, Fintype.sum_eq_single i]
  · intro r hr
    rcases lt_or_gt_of_ne hr with hri | hir
    · rw [hV hri, zero_mul]
    · have hz : X r k = 0 := by
        by_contra hx
        have := h r k hx
        omega
      rw [hz, mul_zero]
  · intro s hs
    rcases lt_or_gt_of_ne hs with hsk | hks
    · suffices (V * X) i s = 0 by rw [this, zero_mul]
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro r _
      by_cases hri : r < i
      · rw [hV hri, zero_mul]
      have hz : X r s = 0 := by
        by_contra hx
        have := h r s hx
        omega
      rw [hz, mul_zero]
    · rw [hW hks, mul_zero]

private theorem coeff (h : ∀ a : ↥s, ∀ i k, read (B a) i k ≠ 0 → ξ i - ξ k = a.val)
    (a : ↥s) (i k : Fin n) (ha : read (B a) i k ≠ 0) (y : Y) :
    read y i k = B.repr y a * read (B a) i k := by
  conv_lhs => rw [← B.sum_repr y, map_sum, Matrix.sum_apply]
  rw [Fintype.sum_eq_single a]
  · rw [map_smul, Matrix.smul_apply, smul_eq_mul]
  · intro b hba
    have hb : read (B b) i k = 0 := by
      by_contra hn
      exact hba (Subtype.ext ((h b i k hn).symm.trans (h a i k ha)))
    rw [map_smul, Matrix.smul_apply, hb, smul_zero]

private theorem inverse_upper (hu : U.val.IsUpperTriangular) : (U⁻¹).val.IsUpperTriangular := by
  let := U.invertible
  simpa only [Matrix.GeneralLinearGroup.coe_inv] using Matrix.blockTriangular_inv_of_blockTriangular hu

private theorem diag (hu : U.val.IsUpperTriangular) (hd : ∀ i, U.val i i = ((τ (ξ i)).toMul : ℂ))
    (i k : Fin n) : U.val i i * (U⁻¹).val k k = ((τ (ξ i - ξ k)).toMul : ℂ) := by
  have hi := inverse_upper hu
  have he := congrArg (fun X : Mat n => X k k) U.mul_inv
  rw [Matrix.mul_apply, Matrix.one_apply_eq, Fintype.sum_eq_single k] at he
  · rw [hd k] at he
    rw [hd, map_sub, toMul_sub, Units.val_div_eq_div_val, div_eq_mul_inv,
      ← inv_eq_of_mul_eq_one_right he]
  · intro r hr
    rcases lt_or_gt_of_ne hr with h | h
    · rw [hu h, zero_mul]
    · rw [hi h, mul_zero]

private theorem weights (m : Module.End ℂ Y) (B : Module.Basis ↥s ℂ Y)
    (hinj : Function.Injective read)
    (h : ∀ a : ↥s, ∀ i k, read (B a) i k ≠ 0 → ξ i - ξ k = a.val)
    (hu : U.val.IsUpperTriangular) (hd : ∀ i, U.val i i = ((τ (ξ i)).toMul : ℂ))
    (hm : ∀ x, read (m x) = U.val * read x * (U⁻¹).val) : HasWeights m τ s := by
  have hx (a : ↥s) : read (B a) ≠ 0 := by
    intro he
    exact B.ne_zero a (hinj (he.trans (map_zero read).symm))
  choose p hp using fun a => exists_top _ (hx a)
  let d (a : ↥s) : ℤ := ((p a).1.val : ℤ) - (p a).2.val
  have step (a b : ↥s) (hab : d b ≤ d a) :
      B.repr (m (B b)) a = ((τ a.val).toMul : ℂ) * B.repr (B b) a := by
    let i := (p a).1
    let k := (p a).2
    have ha : read (B a) i k ≠ 0 := (hp a).1
    apply mul_right_cancel₀ ha
    rw [← coeff h a i k ha, hm, leading_entry hu (inverse_upper hu) i k
      (fun r l hh => ((hp b).2 r l hh).trans hab), mul_assoc _ (B.repr (B b) a),
      ← coeff h a i k ha, ← h a i k ha, ← diag hu hd]
    ring
  let e : Fin s.card ≃ ↥s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let f := (Tuple.sort (d ∘ e)).trans e
  refine ⟨f, B.reindex f.symm, ?_, ?_⟩
  · intro i j hji
    have hlt : j < i := hji
    have hij : d (f j) ≤ d (f i) := Tuple.monotone_sort (d ∘ e) hlt.le
    rw [LinearMap.toMatrix_apply, Module.Basis.reindex_apply, Module.Basis.repr_reindex_apply,
      Equiv.symm_symm, step _ _ hij]
    simp [Module.Basis.repr_self, hlt.ne']
  · intro i
    rw [LinearMap.toMatrix_apply, Module.Basis.reindex_apply, Module.Basis.repr_reindex_apply,
      Equiv.symm_symm, step _ _ le_rfl]
    simp

end LeviRoot

open LeviRoot

theorem leviRootMatrices : LeviRootMatricesStatement.{t,u,v} := by
  intro T _ Y _ _ Z _ _ n A P j τ s B ξ read hinj h U hu hd ha
  let m : Module.End ℂ Y := A * j.conj P.symm.toLinearMap
  refine ⟨j,m,?_,weights m B hinj h hu hd ?_⟩
  · ext x
    simp [m, Module.End.mul_apply, LinearEquiv.conj_apply_apply]
  · intro x
    simp only [m, Module.End.mul_apply, LinearEquiv.conj_apply_apply, LinearEquiv.coe_coe,
      ha, LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]

end Langlands.Endoscopy.GenericIntertwining
