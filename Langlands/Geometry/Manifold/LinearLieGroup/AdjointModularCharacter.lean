import Langlands.Geometry.Manifold.LinearLieGroup.AdjointHaar
import Langlands.Representation.Aubert.General.SemidirectModularCharacter

/-! # The modular character of an exponential linear Lie group -/

set_option autoImplicit false

noncomputable section

namespace Langlands.LinearLieGroup.IsExpLieAlgebra

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped NNReal Topology

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  [CompleteSpace A] [FiniteDimensional ℝ A]
  {G : Subgroup Aˣ} {V : Submodule ℝ A} (h : IsExpLieAlgebra G V)

local notation "d" => Module.finrank ℝ V
private local instance : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A

/-- The absolute value of the real determinant of the adjoint action of `g`
on the exponential Lie algebra. -/
def absDetAdjoint (g : G) : ℝ :=
  |(h.adjoint g).toLinearMap.det|

/-- The modular character of a closed real linear group is the absolute
determinant of the adjoint action on its exponential Lie algebra. -/
theorem modularCharacter_eq_absDetAdjoint (g : G) :
    let : LocallyCompactSpace G := h.locallyCompactSpace
    (modularCharacter g : ℝ) = h.absDetAdjoint g := by
  let : LocallyCompactSpace G := h.locallyCompactSpace
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := haar
  let e := Langlands.Aubert.General.innerConjugation g
  let a := mulEquivHaarChar e
  let T := h.adjoint g
  let b := Module.finBasis ℝ V
  let b' := b.map T
  have hexp (X : V) : e (h.expG X) = h.expG (T X) := by
    apply Subtype.ext
    apply Units.ext
    change (g.val : A) * NormedSpace.exp (X : A) * ((g.val⁻¹ : Aˣ) : A) =
      NormedSpace.exp (T X : A)
    rw [adjoint_val, NormedSpace.exp_units_conj]
  have hbox (ε : ℝ) : e '' h.exponentialBox b ε = h.exponentialBox b' ε := by
    unfold exponentialBox
    rw [← image_comp]
    apply EqOn.image_eq
    intro x _
    simp only [Function.comp_apply, b', Module.Basis.map_equivFun, LinearEquiv.symm_trans_apply,
      LinearEquiv.symm_symm, hexp]
  have hvol (ε : ℝ) :
      μ.real (h.exponentialBox b' ε) = (a : ℝ) * μ.real (h.exponentialBox b ε) := by
    rw [← hbox]
    have hc : μ.comap e (h.exponentialBox b ε) = μ (e '' h.exponentialBox b ε) :=
      e.toHomeomorph.measurableEmbedding.comap_apply _ _
    rw [measureReal_def, ← hc, ← measureReal_def]
    rw [← mulEquivHaarChar_smul_eq_comap μ e, measureReal_nnreal_smul_apply]
  obtain ⟨c, hc, hlim⟩ := h.exists_expHaarVolumeLimit μ b
  change ∀ B : Module.Basis (Fin d) ℝ V,
    Tendsto (fun ε : ℝ => μ.real (h.exponentialBox B ε) / (2 * ε) ^ d)
      (𝓝[>] 0) (𝓝 (c * |(B.equivFun.symm.trans b.equivFun).toLinearMap.det|)) at hlim
  have hb : (b.equivFun.symm.trans b.equivFun).toLinearMap.det = 1 := by simp
  have hb' : (b'.equivFun.symm.trans b.equivFun).toLinearMap.det = T.toLinearMap.det := by
    have he : b'.equivFun.symm.trans b.equivFun = (b.equivFun.symm.trans T).trans b.equivFun := by
      ext x
      simp [b', Module.Basis.map_equivFun]
    rw [he]
    simpa only [LinearEquiv.coe_det] using congrArg Units.val (LinearEquiv.det_conj T b.equivFun)
  have h₁ : Tendsto (fun ε : ℝ => μ.real (h.exponentialBox b ε) / (2 * ε) ^ d)
      (𝓝[>] 0) (𝓝 c) := by simpa only [hb, abs_one, mul_one] using hlim b
  have h₂ : Tendsto (fun ε : ℝ => μ.real (h.exponentialBox b' ε) / (2 * ε) ^ d)
      (𝓝[>] 0) (𝓝 ((a : ℝ) * c)) := by
    simpa only [hvol, mul_div_assoc] using (tendsto_const_nhds (x := (a : ℝ))).mul h₁
  change (modularCharacter g : ℝ) = |T.toLinearMap.det|
  rw [Langlands.Aubert.General.modularCharacter_eq_innerConjugation]
  change (a : ℝ) = |T.toLinearMap.det|
  apply mul_right_cancel₀ hc.ne'
  exact tendsto_nhds_unique h₂ (by simpa only [hb', mul_comm c] using hlim b')

end Langlands.LinearLieGroup.IsExpLieAlgebra
