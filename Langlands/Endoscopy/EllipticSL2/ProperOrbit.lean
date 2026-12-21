import Langlands.Endoscopy.EllipticSL2.Orbital
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Algebra.Group.Matrix

/-! # Properness of regular elliptic orbit maps -/

noncomputable section

open scoped MatrixGroups
open Metric

namespace Langlands.Endoscopy.EllipticSL2

variable {F : Type} [NormedField F] {d : F}

/-- Quadratic norm in the coordinates of the elliptic matrix. -/
def normForm (d : F) (p : F × F) : F := p.1 ^ 2 - d * p.2 ^ 2

theorem normForm_continuous (d : F) : Continuous (normForm d) := by
  unfold normForm
  fun_prop

theorem normForm_eq_zero [Fact (¬ IsSquare d)] (p : F × F) : normForm d p = 0 ↔ p = 0 := by
  constructor
  · intro hp
    have he := sub_eq_zero.mp hp
    by_cases h : p.2 = 0
    · simp [h] at he
      exact Prod.ext he h
    · exfalso
      apply (Fact.out : ¬ IsSquare d)
      exact (isSquare_iff_exists_sq _).mpr ⟨p.1 / p.2, by rw [div_pow, eq_div_iff (pow_ne_zero _ h), he]⟩
  · rintro rfl
    simp [normForm]

private theorem scale_pair (p : F × F) :
    ∃ a : F, ∃ w : F × F, w ∈ sphere (0 : F × F) 1 ∧ a • w = p := by
  by_cases hp : p = 0
  · exact ⟨0, (1, 0), by simp [Prod.norm_def], by simp [hp]⟩
  obtain ⟨a, ha⟩ : ∃ a : F, ‖a‖ = ‖p‖ := by
    rw [Prod.norm_def]
    rcases le_total ‖p.1‖ ‖p.2‖ with h | h
    · exact ⟨p.2, (max_eq_right h).symm⟩
    · exact ⟨p.1, (max_eq_left h).symm⟩
  have hne := norm_ne_zero_iff.mpr hp
  refine ⟨a, a⁻¹ • p, ?_, smul_inv_smul₀ (norm_ne_zero_iff.mp (ha.symm ▸ hne)) _⟩
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, ha, inv_mul_cancel₀ hne]

variable [ProperSpace F]

/-- Properness follows by restricting the norm to a compact sphere, then taking
preimages by the scalar squaring map. -/
theorem normForm_proper [Fact (¬ IsSquare d)] : IsProperMap (normForm d) := by
  have hsq : IsProperMap (fun x : F => x ^ 2) := by
    convert (Polynomial.X ^ 2 : Polynomial F).isProperMap_eval (by simp) using 1
    funext x
    simp
  refine isProperMap_iff_isCompact_preimage.mpr ⟨normForm_continuous d, ?_⟩
  intro C hC
  let S := sphere (0 : F × F) 1
  have hS : IsCompact S := isCompact_sphere _ _
  let r := fun q : F × (F × F) => q.1 / normForm d q.2
  have hc : ContinuousOn r (C ×ˢ S) := by
    refine continuous_fst.continuousOn.div ((normForm_continuous d).comp continuous_snd).continuousOn ?_
    intro q hq h
    have hw := mem_sphere_zero_iff_norm.mp hq.2
    rw [(normForm_eq_zero _).mp h, norm_zero] at hw
    exact zero_ne_one hw
  have hb := hsq.isCompact_preimage ((hC.prod hS).image_of_continuousOn hc)
  refine ((hb.prod hS).image (continuous_fst.smul continuous_snd)).of_isClosed_subset
    (hC.isClosed.preimage (normForm_continuous d)) ?_
  intro p hp
  obtain ⟨a, w, hw, rfl⟩ := scale_pair p
  refine ⟨(a, w), ⟨?_, hw⟩, rfl⟩
  refine ⟨(normForm d (a • w), w), ⟨hp, hw⟩, ?_⟩
  change normForm d (a • w) / normForm d w = a ^ 2
  have hne : normForm d w ≠ 0 := by
    intro h
    have h1 := mem_sphere_zero_iff_norm.mp hw
    rw [(normForm_eq_zero _).mp h, norm_zero] at h1
    exact zero_ne_one h1
  rw [div_eq_iff hne]
  simp only [normForm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- Coordinates of the second and first columns used to recover their norms. -/
def columns (u : Fˣ) (x : SL(2, F)) : (F × F) × (F × F) :=
  (((u : F) * x.val 1 1, x.val 0 1), ((u : F) * x.val 1 0, x.val 0 0))

omit [ProperSpace F] in
theorem columns_proper (u : Fˣ) : IsProperMap (columns u) := by
  let g := fun q : (F × F) × (F × F) => !![q.2.2, q.1.2; q.2.1 / (u : F), q.1.1 / (u : F)]
  refine isProperMap_of_comp_of_t2 (g := g) ?_ ?_ ?_
  · unfold columns
    fun_prop
  · apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp [g] <;> fun_prop
  · have he : g ∘ columns u = fun x : SL(2, F) => x.val := by
      funext x
      ext i j
      fin_cases i <;> fin_cases j <;> simp [g, columns, u.ne_zero]
    rw [he]
    exact Matrix.SpecialLinearGroup.isClosedEmbedding_val.isProperMap

variable [Fact (¬ IsSquare d)] {z : Torus d}

theorem scaled_proper (hz : z.val.val.im ≠ 0) (u : Fˣ) :
    IsProperMap (fun x : SL(2, F) => x⁻¹ * scaled z u * x) := by
  let g := fun y : SL(2, F) => ((u : F) * y.val 0 1 / z.val.val.im,
    -(u : F) * y.val 1 0 / z.val.val.im)
  refine isProperMap_of_comp_of_t2 (g := g) (by fun_prop) (by unfold g; fun_prop) ?_
  have he : g ∘ (fun x : SL(2, F) => x⁻¹ * scaled z u * x) =
      Prod.map (normForm d) (normForm d) ∘ columns u := by
    funext x
    simp only [Function.comp_apply, g, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_inv]
    apply Prod.ext <;>
      simp [Matrix.adjugate_fin_two,
        Matrix.mul_apply, Fin.sum_univ_two, scaled, normForm, columns] <;>
      field_simp <;> ring
  rw [he]
  exact (normForm_proper.prodMap normForm_proper).comp (columns_proper u)

theorem orbitRep_proper (hz : z.val.val.im ≠ 0) (u : Fˣ) (i : Bool) :
    IsProperMap (fun x : SL(2, F) => x⁻¹ * orbitRep z u i * x) := by
  cases i
  · have he : scaled z 1 = embed d z := by
      ext j k
      fin_cases j <;> fin_cases k <;> simp [scaled, embed, matrix] <;> rfl
    rw [orbitRep, ← he]
    exact scaled_proper hz 1
  · exact scaled_proper hz u

end Langlands.Endoscopy.EllipticSL2
