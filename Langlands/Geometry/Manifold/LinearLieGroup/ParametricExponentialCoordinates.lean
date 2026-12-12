import Langlands.Geometry.Manifold.LinearLieGroup.ProductCoordinates
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-! # Local coordinates with a real parameter on a linear Lie group -/

noncomputable section

open Set

set_option autoImplicit false

namespace Langlands.LinearLieGroup.IsExpLieAlgebra

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} (h : IsExpLieAlgebra G 𝔤)

/-- A family with the identity infinitesimal coordinate at its base point has
local coordinates which preserve the parameter. -/
def ParametricExponentialCoordinatesStatement
    {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
    {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} (_h : IsExpLieAlgebra G 𝔤) : Prop :=
  ∀ (g : G) (f : ℝ × 𝔤 → G), Continuous f → f 0 = g →
    let m (p : ℝ × 𝔤) : 𝔸 := ((g⁻¹ * f p : G) : 𝔸ˣ)
    ContDiffAt ℝ 1 m 0 →
    HasFDerivAt m (𝔤.subtypeL.comp (ContinuousLinearMap.snd ℝ ℝ 𝔤)) 0 →
    ∃ e : OpenPartialHomeomorph (ℝ × 𝔤) (ℝ × G),
      (0 : ℝ × 𝔤) ∈ e.source ∧ (0, g) ∈ e.target ∧
      EqOn e (fun p => (p.1, f p)) e.source

theorem parametricExponentialCoordinates :
    h.ParametricExponentialCoordinatesStatement := by
  intro g f hf hf₀ m hm hdm
  let eG := (OpenPartialHomeomorph.refl ℝ).prod (h.chart g)
  let F (p : ℝ × 𝔤) : ℝ × G := (p.1, f p)
  let Y (p : ℝ × 𝔤) : ℝ × 𝔤 := eG (F p)
  have hm₀ : m 0 = 1 := by
    change (((g⁻¹ * f 0 : G) : 𝔸ˣ) : 𝔸) = 1
    rw [hf₀, inv_mul_cancel]
    rfl
  let log := (expPartialHomeomorph 𝔸).symm
  have hlog : ContDiffAt ℝ 1 log (m 0) := by
    rw [hm₀]
    exact (contDiffOn_expPartialHomeomorph_symm 𝔸).contDiffAt
      ((expPartialHomeomorph 𝔸).open_target.mem_nhds (one_mem_expPartialHomeomorph_target 𝔸))
  have hdlog : HasFDerivAt log (1 : 𝔸 →L[ℝ] 𝔸) (m 0) := by
    rw [hm₀]
    exact hasFDerivAt_expSymm_one
  have hY : ContDiffAt ℝ 1 Y 0 :=
    contDiffAt_fst.prodMk ((subspaceProj 𝔤).contDiff.contDiffAt.comp 0 (hlog.comp 0 hm))
  have hdY : HasFDerivAt Y
      ((ContinuousLinearEquiv.refl ℝ (ℝ × 𝔤) : (ℝ × 𝔤) ≃L[ℝ] (ℝ × 𝔤)) :
        (ℝ × 𝔤) →L[ℝ] (ℝ × 𝔤)) 0 := by
    have hd := (subspaceProj 𝔤).hasFDerivAt.comp (0 : ℝ × 𝔤) (hdlog.comp (0 : ℝ × 𝔤) hdm)
    refine ((ContinuousLinearMap.fst ℝ ℝ 𝔤).hasFDerivAt.prodMk hd).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro p
    change (p.1, subspaceProj 𝔤 ((1 : 𝔸 →L[ℝ] 𝔸) (p.2 : 𝔸))) = p
    simp
  let i := hY.toOpenPartialHomeomorph Y hdY one_ne_zero
  let S := F ⁻¹' eG.source
  have hF : Continuous F := continuous_fst.prodMk hf
  have hS : IsOpen S := eG.open_source.preimage hF
  have h₀S : (0 : ℝ × 𝔤) ∈ S := by
    change (0 : ℝ) ∈ univ ∧ (((g⁻¹ * f 0 : G) : 𝔸ˣ) : 𝔸) ∈ h.nhdOne
    refine ⟨mem_univ _, ?_⟩
    change m 0 ∈ h.nhdOne
    rw [hm₀]
    exact h.one_mem_nhdOne
  let e := (i.restrOpen S hS).trans eG.symm
  have h₀e : (0 : ℝ × 𝔤) ∈ e.source :=
    ⟨⟨hY.mem_toOpenPartialHomeomorph_source hdY one_ne_zero, h₀S⟩, eG.map_source h₀S⟩
  have he : EqOn e F e.source := fun p hp => eG.left_inv hp.1.2
  refine ⟨e, h₀e, ?_, he⟩
  have htarget := e.map_source h₀e
  rw [he h₀e] at htarget
  simpa [F, hf₀] using htarget

end Langlands.LinearLieGroup.IsExpLieAlgebra
