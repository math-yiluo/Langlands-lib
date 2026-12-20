import Langlands.Covering.KazhdanPatterson.KPTraceLiftedPolar

/-! # Transpose on a real covering group -/

noncomputable section
set_option maxHeartbeats 600000
namespace Langlands.KazhdanPatterson.RealTriangularLift
open Matrix Langlands.Archimedean KPArchRadial
open scoped unitInterval Matrix.Norms.Operator

variable {m : ℕ} {G : Type*} [Group G] [TopologicalSpace G] (D : RealTriangularLift m G)
  (hp : IsCoveringMap D.proj)
local notation "P" => (Subtype (Matrix.PosDef (n := Fin m) (R := ℝ)))
local notation "k" => (D.polarLift hp)

/-- The full preimage of the orthogonal subgroup. -/
def orthogonal : Subgroup G := (unitaryCompact ℝ m).comap D.proj

theorem mem_orthogonal {g : G} : g ∈ D.orthogonal ↔ (D.proj g).valᵀ * (D.proj g).val = 1 :=
  mem_orthogonalGroup_iff' _ _

theorem polarLift_mem (g : G) : k g ∈ D.orthogonal := by
  rw [D.mem_orthogonal, D.proj_polarLift]
  exact realPolar_orthogonal (D.proj g).isUnit

theorem proj_inv_of_mem {g : G} (hg : g ∈ D.orthogonal) :
    (D.proj g⁻¹).val = (D.proj g).valᵀ := by
  apply (D.proj g).isUnit.mul_right_cancel
  rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one, D.mem_orthogonal.mp hg]

variable [IsTopologicalGroup G]

theorem polarLift_of_mem {g : G} (hg : g ∈ D.orthogonal) : k g = g := by
  have h := D.polarLift_orthogonal_mul hp g 1 1 (D.mem_orthogonal.mp hg)
    (D.mem_orthogonal.mp D.orthogonal.one_mem)
  simpa only [mul_one, D.polarLift_one] using h

/-- The transpose of a polar decomposition reverses the factors and inverts the rotation. -/
def transposeLift (g : G) : G := (k g)⁻¹ * g * (k g)⁻¹

theorem continuous_transposeLift : Continuous (D.transposeLift hp) :=
  ((D.continuous_polarLift hp).inv.mul continuous_id).mul (D.continuous_polarLift hp).inv

theorem transposeLift_of_mem {g : G} (hg : g ∈ D.orthogonal) : D.transposeLift hp g = g⁻¹ := by
  rw [transposeLift, D.polarLift_of_mem hp hg, inv_mul_cancel, one_mul]

omit [IsTopologicalGroup G] in
theorem transposeLift_diagonal (t : Fin m → ℝ) :
    D.transposeLift hp (D.lift (t,1)) = D.lift (t,1) := by
  rw [transposeLift, D.polarLift_diagonal, inv_one, one_mul, mul_one]

theorem polarLift_transposeLift (g : G) : k (D.transposeLift hp g) = (k g)⁻¹ := by
  have hi := D.mem_orthogonal.mp (D.orthogonal.inv_mem (D.polarLift_mem hp g))
  rw [transposeLift, D.polarLift_orthogonal_mul hp _ _ _ hi hi, inv_mul_cancel, one_mul]

theorem transposeLift_involutive : Function.Involutive (D.transposeLift hp) := by
  intro g
  rw [transposeLift, D.polarLift_transposeLift, inv_inv, transposeLift]
  group

omit [IsTopologicalGroup G] in
theorem proj_transposeLift (g : G) : (D.proj (D.transposeLift hp g)).val = (D.proj g).valᵀ := by
  have he : (k g)⁻¹ * g = D.positiveLift hp (D.stretch g) := by
    rw [polarLift, _root_.mul_inv_rev, inv_inv, inv_mul_cancel_right]
  have hs : (D.stretch g).valᵀ = (D.stretch g).val := (D.stretch g).property.isHermitian.eq
  have hg : (D.proj g).val = (D.proj (k g)).val * (D.stretch g).val := by
    rw [proj_polarLift]
    exact (realPolar_mul_positive (D.proj g).isUnit).symm
  rw [transposeLift, he, map_mul, Units.val_mul, proj_positiveLift, D.proj_inv_of_mem
    (D.polarLift_mem hp g), hg, transpose_mul, hs]

private theorem path_to_polar (g : G) : ∃ p : C(I, G), p 0 = k g ∧ p 1 = g := by
  let H := D.stretch g
  let Y : C(I,P) := {
    toFun t := ⟨(1-(t : ℝ)) • 1 + (t : ℝ) • H.val, by
      rcases t.property.1.eq_or_lt with ht|ht
      · simp [← ht, PosDef.one]
      · exact PosDef.posSemidef_add (PosSemidef.one.smul (sub_nonneg.mpr t.property.2))
          (H.property.smul ht)⟩
    continuous_toFun := by apply Continuous.subtype_mk; fun_prop }
  have h₀ : Y 0 = ⟨1,PosDef.one⟩ := by apply Subtype.ext; simp [Y]
  have h₁ : Y 1 = H := by apply Subtype.ext; simp [Y]
  refine ⟨⟨fun t => k g * D.positiveLift hp (Y t),
    continuous_const.mul ((D.continuous_positiveLift hp).comp Y.continuous)⟩, ?_, ?_⟩
  · change k g * D.positiveLift hp (Y 0) = _
    rw [h₀, positiveLift_one, mul_one]
  · change k g * D.positiveLift hp (Y 1) = _
    rw [h₁, polarLift, inv_mul_cancel_right]

theorem transposeLift_mul (g h : G) :
    D.transposeLift hp (g*h) = D.transposeLift hp h * D.transposeLift hp g := by
  obtain ⟨p,hp₀,hp₁⟩ := D.path_to_polar hp g
  obtain ⟨q,hq₀,hq₁⟩ := D.path_to_polar hp h
  have hc := D.continuous_transposeLift hp
  have he : (fun t => D.transposeLift hp (p t * q t)) =
      fun t => D.transposeLift hp (q t) * D.transposeLift hp (p t) := by
    refine hp.eq_of_comp_eq (hc.comp (p.continuous.mul q.continuous))
      ((hc.comp q.continuous).mul (hc.comp p.continuous)) ?_ 0 ?_
    · funext t
      apply Units.ext
      simp only [Function.comp_apply, proj_transposeLift, map_mul, Units.val_mul, transpose_mul]
    · have hg := D.polarLift_mem hp g
      have hh := D.polarLift_mem hp h
      rw [hp₀, hq₀, D.transposeLift_of_mem hp (D.orthogonal.mul_mem hg hh),
        D.transposeLift_of_mem hp hg, D.transposeLift_of_mem hp hh, _root_.mul_inv_rev]
  simpa only [hp₁, hq₁] using congrFun he 1

/-- The continuous anti-involution covering matrix transpose. -/
def transposeHomeomorph : G ≃ₜ G where
  toFun := D.transposeLift hp
  invFun := D.transposeLift hp
  left_inv := D.transposeLift_involutive hp
  right_inv := D.transposeLift_involutive hp
  continuous_toFun := D.continuous_transposeLift hp
  continuous_invFun := D.continuous_transposeLift hp

end Langlands.KazhdanPatterson.RealTriangularLift
