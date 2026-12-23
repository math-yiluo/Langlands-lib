import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitEntire

/-! # The positive height direction of a compatible split root -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence RootFourier
open scoped ComplexConjugate Matrix

universe u v

variable {F : Type*} [RCLike F]

/-- The positive real diagonal in the split root over either field. -/
def splitScale (F : Type*) [RCLike F] (t : ℝ) : Fˣ :=
  Units.mk0 (Real.exp t : F) (by exact_mod_cast (Real.exp_pos t).ne')

private theorem scale_sq (x : F) :
    (splitScale F (Split.height x / 2) : F) ^ 2 = 1 + x * conj x := by
  have he : Real.exp (Split.height x / 2) ^ 2 = 1 + ‖x‖ ^ 2 := by
    rw [sq, ← Real.exp_add, add_halves, Split.height, Real.exp_log (by positivity)]
  change (↑(Real.exp (Split.height x / 2)) : F) ^ 2 = _
  rw [← RCLike.ofReal_pow, he, RCLike.ofReal_add, RCLike.ofReal_one, RCLike.mul_conj,
    RCLike.ofReal_pow]

/-- Iwasawa factors in the inverse chart, with a unitary compact factor. -/
theorem split_chart_inverse (x : F) :
    ∃ (k : SL2.G F) (y : F), k.valᴴ * k.val = 1 ∧
      (SL2.chart x)⁻¹ = k * (sl2Diag (splitScale F (Split.height x / 2)) * sl2Upper y) := by
  let a := splitScale F (Split.height x / 2)
  let r : F := a
  have hr : r ≠ 0 := a.ne_zero
  have hc : conj r = r := RCLike.conj_ofReal _
  have hs : r ^ 2 = 1 + x * conj x := scale_sq x
  let k : SL2.G F := ⟨!![x / r, 1 / r; -1 / r, conj x / r], by
    rw [Matrix.det_fin_two]
    change x / r * (conj x / r) - 1 / r * (-1 / r) = 1
    field_simp
    linear_combination -hs⟩
  refine ⟨k, conj x / r ^ 2, ?_, ?_⟩
  · have he : k.valᴴ = (k⁻¹).val := by
      rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [k, Matrix.conjTranspose_apply, ← starRingEnd_apply, hc,
        neg_div]
    rw [he, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  · have hi : ((SL2.chart x)⁻¹).val = !![x, 1; -1, 0] := by
      rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
      simp [SL2.chart_matrix]
      rfl
    change _ = k * (sl2Diag a * sl2Upper _)
    apply Subtype.ext
    rw [hi, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [k, sl2Diag, sl2Upper, Matrix.mul_apply, Fin.sum_univ_two, Units.val_inv_eq_inv_val,
        show (a : F) = r from rfl] <;> field_simp <;> ring_nf
    all_goals linear_combination hs

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R} {ι : SL2.G F →ₜ* G}

/-- Compatibility of the compact subgroup, the positive diagonal and the upper root
with the chosen parabolic. The positive diagonal generator is a positive multiple
of the trace dual of a positive root. -/
structure SplitIwasawa (ι : SL2.G F →ₜ* G) (P : ParabolicPair R) where
  compact : ∀ k : SL2.G F, k.valᴴ * k.val = 1 → ι k ∈ R.maximalCompact
  unipotent : ∀ y, ι (sl2Upper y) ∈ P.nilradicalSubgroup
  H : P.splitPart
  diagonal : ∀ t, ι (sl2Diag (splitScale F t)) = P.splitPartExp (t • H)
  positive : ∃ α ∈ P.positiveRoots, ∃ A : P.splitPart, P.IsTraceDual α A ∧
    ∃ r : ℝ, 0 < r ∧ H = r • A

namespace SplitIwasawa

variable (p : SplitIwasawa ι P)

theorem chart (x : F) :
    P.iwasawaHeight (ι (SL2.chart x))⁻¹ = (Split.height x / 2) • p.H := by
  obtain ⟨k, y, hk, he⟩ := split_chart_inverse x
  let X := (Split.height x / 2) • p.H
  let s : P.inducingSubgroup := ⟨P.splitPartExp X * ι (sl2Upper y), P.inducingSubgroup.mul_mem
    (P.leviSubgroup_le_inducingSubgroup (P.splitPartExp X).property)
    (P.nilradicalSubgroup_le_inducingSubgroup (p.unipotent y))⟩
  rw [← map_inv, he, map_mul, map_mul, p.diagonal]
  exact (P.iwasawaHeight_eq (k := ⟨_, p.compact k hk⟩) (s := s) rfl).trans
    (P.splitCoord_inducingLevi_splitPartExp_mul (p.unipotent y) s rfl)

/-- Normalize a real positive functional to take the value two on the diagonal. -/
theorem normalized : ∃ δ ∈ P.positiveConeTranslate 0, δ p.H = 2 := by
  obtain ⟨ν, hν⟩ := P.nonempty_positiveConeTranslate 0
  let l := Complex.reCLM.toLinearMap.comp (show P.splitPart →ₗ[ℝ] ℂ from ν)
  have hl : 0 < l p.H := by
    obtain ⟨α, hα, A, hA, r, hr, he⟩ := p.positive
    rw [he, map_smul, smul_eq_mul]
    exact mul_pos hr (hν α hα A hA)
  refine ⟨ParabolicPair.ComplexDual.ofReal P ((2 / l p.H) • l), ?_, ?_⟩
  · intro α hα A hA
    change 0 < ((↑((2 / l p.H) * l A) : ℂ)).re
    rw [Complex.ofReal_re]
    exact mul_pos (by positivity) (hν α hα A hA)
  · change (↑((2 / l p.H) * l p.H) : ℂ) = 2
    rw [div_mul_cancel₀ _ hl.ne']
    norm_num

/-- The height used by the scalar damping deformation is realized on the exponent space. -/
def direction : SplitDirection ι P where
  δ := p.normalized.choose
  pos := p.normalized.choose_spec.1
  height x := by
    rw [p.chart, map_smul, p.normalized.choose_spec.2, Complex.real_smul, Complex.ofReal_div,
      Complex.ofReal_ofNat]
    ring

end SplitIwasawa
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
