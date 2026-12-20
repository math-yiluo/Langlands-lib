import Langlands.Endoscopy.Tempered.SplitDilationStatement
import Langlands.Endoscopy.Tempered.SplitCentralizerProof

noncomputable section
namespace Langlands.Endoscopy.SplitBC
universe u
namespace Principal
variable {F : Type u} [Field F] {b : Family} {n : ℕ}

private def coords (b : Family) (n : ℕ) (t : Fˣ) (i : Fin n) : Fˣ :=
  t ^ i.val / t ^ (row b i).rev.val

private theorem weights (t : Fˣ) (i : Index b n) :
    weight b i (coords b n t) = t ^ i.val / t ^ i.rev.val := by
  rw [weight]
  split
  next h => rfl
  next h =>
    split
    next h' =>
      change (t ^ i.rev.val / t ^ i.rev.rev.val)⁻¹ = _
      rw [Fin.rev_rev, inv_div]
    next h' =>
      have hi := i.isLt
      have he : i.rev.val = i.val := by
        rw [Fin.val_rev] at h' ⊢
        cases b <;> simp only [size] at hi h' ⊢ <;> omega
      rw [he, div_self']
      rfl

private theorem dilates {Y : Mat b n F} (h : Shift Y) (t : Fˣ) :
    (diagonal b (coords b n t)).val * Y * ((diagonal b (coords b n t))⁻¹).val =
      t.val ^ 2 • Y := by
  rw [← map_inv]
  have hd (s : Fin n → Fˣ) : (diagonal b s).val = Matrix.diagonal (fun i => (weight b i s).val) := rfl
  ext i j
  rw [hd, hd, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  by_cases hij : Y i j = 0
  · simp [hij]
  have he := (h i j).mp hij
  have hr : j.rev.val = i.rev.val + 1 := by rw [Fin.val_rev, Fin.val_rev]; omega
  have hu : weight b i (coords b n t) * weight b j (coords b n t)⁻¹ = t ^ 2 := by
    rw [map_inv, weights, weights, he, hr, pow_succ, pow_succ, sq]
    rw [inv_div, div_mul_div_comm, div_eq_iff_eq_mul]
    ac_rfl
  rw [mul_right_comm, ← Units.val_mul, hu, Units.val_pow_eq_pow_val]

private theorem sum_weights (n : ℕ) : (∑ i : Fin n, 2 * (2 * i.val + 1)) = 2 * n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    ring

private theorem conjugation_det (Y : Mat b n F) (g : points b n F) (t : Fˣ)
    (hg : g.val.val * Y * (g.val⁻¹).val = (t.val ^ 2) • Y)
    (hi : LinearIndependent F (fun i : Fin n => Y ^ (2 * i.val + 1)))
    (he : Submodule.span F (Set.range (fun i : Fin n => Y ^ (2 * i.val + 1))) = lieCentralizer Y) :
    ∃ e : lieCentralizer Y ≃ₗ[F] lieCentralizer Y,
      (∀ M : lieCentralizer Y, (e M).val = g.val.val * M.val * (g.val⁻¹).val) ∧
      LinearEquiv.det e = t ^ (2 * n ^ 2) := by
  let L := LinearMap.mulLeftRight F (g.val.val,(g.val⁻¹).val)
  have hL (k : ℕ) : L (Y ^ k) = t.val ^ (2 * k) • (Y ^ k) := by
    change g.val.val * Y ^ k * (g.val⁻¹).val = _
    rw [← Units.conj_pow, hg, smul_pow, pow_mul]
  have hmem : ∀ M ∈ lieCentralizer Y, L M ∈ lieCentralizer Y := by
    change lieCentralizer Y ≤ (lieCentralizer Y).comap L
    rw [← he, Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    change L (Y ^ (2 * i.val + 1)) ∈ Submodule.span F (Set.range (fun j : Fin n => Y ^ (2 * j.val + 1)))
    rw [hL]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  let l := L.restrict hmem
  have hinj : Function.Injective l := by
    intro M N h
    apply Subtype.ext
    have e := congrArg Subtype.val h
    change g.val.val * M.val * (g.val⁻¹).val = g.val.val * N.val * (g.val⁻¹).val at e
    have ee := congrArg (fun A => (g.val⁻¹).val * A * g.val.val) e
    simpa only [mul_assoc, Units.inv_mul, mul_one, Units.inv_mul_cancel_left] using ee
  let e := LinearEquiv.ofInjectiveEndo l hinj
  refine ⟨e, fun M => rfl, ?_⟩
  let B := (Module.Basis.span hi).map (LinearEquiv.ofEq _ _ he)
  have hB (i : Fin n) : (B i).val = Y ^ (2 * i.val + 1) := by
    simp [B]
  let w (i : Fin n) := t.val ^ (2 * (2 * i.val + 1))
  have hev (i : Fin n) : e (B i) = w i • B i := by
    apply Subtype.ext
    change L (B i).val = w i • (B i).val
    rw [hB, hL]
  have hmat : LinearMap.toMatrix B B e.toLinearMap = Matrix.diagonal w := by
    ext i j
    rw [LinearMap.toMatrix_apply, LinearEquiv.coe_coe, hev, map_smul, Module.Basis.repr_self,
      Matrix.diagonal_apply]
    by_cases hij : i = j <;> simp [hij]
  apply Units.ext
  rw [LinearEquiv.coe_det, ← LinearMap.det_toMatrix B, hmat, Matrix.det_diagonal,
    Units.val_pow_eq_pow_val]
  unfold w
  rw [Finset.prod_pow_eq_pow_sum, sum_weights]

end Principal
open Principal

/-- The square action has weight `2 * n ^ 2` on the determinant of the Lie centralizer. -/
theorem splitDilation : SplitDilationStatement.{u} := by
  intro F _ _ b n c hc Y t
  let s := coords b n t
  let g : points b n F := ⟨diagonal b s, (torusStatement F b n).2.1 s⟩
  have hg : g.val.val * Y * (g.val⁻¹).val = t.val ^ 2 • Y := dilates (opposite_shift c hc) t
  obtain ⟨_,_,hi,he,_⟩ := splitCentralizer F b n c hc
  exact ⟨g, ⟨s,rfl⟩, hg, conjugation_det Y g t hg hi he⟩

end Langlands.Endoscopy.SplitBC
