import Langlands.Stabilization.Conventions.LeviQuotientStatement

/-! # Proof of the comparison of determinants on subspaces and on quotients -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.Conventions

open Langlands.TraceFormula.TwistedDiscrete.ProperLevi

universe u

/-- If `V = A ⊕ B` and an endomorphism `e` preserves `A` and `B`, then its determinant on `A`
equals its determinant on `V/B`. -/
theorem det_restrict_eq_quotientDet {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (e : V →ₗ[ℝ] V) {A B : Submodule ℝ V} (h : IsCompl A B)
    (hA : ∀ x ∈ A, e x ∈ A) (hB : B ≤ B.comap e) :
    LinearMap.det (e.restrict hA) = quotientDet B e hB := by
  let q := Submodule.quotientEquivOfIsCompl B A h.symm
  have key : B.mapQ B e hB =
      (q.symm : A →ₗ[ℝ] V ⧸ B) ∘ₗ e.restrict hA ∘ₗ (q : V ⧸ B →ₗ[ℝ] A) := by
    apply LinearMap.ext
    intro x
    obtain ⟨a, rfl⟩ := q.symm.surjective x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    rw [Submodule.quotientEquivOfIsCompl_symm_apply, Submodule.quotientEquivOfIsCompl_symm_apply]
    rfl
  unfold quotientDet
  rw [key]
  have hc := LinearMap.det_conj (e.restrict hA) q.symm
  rw [LinearEquiv.symm_symm] at hc
  exact hc.symm

namespace TwistedLeviSpaces

variable {V : Type u} [AddCommGroup V] [Module ℝ V] (S : TwistedLeviSpaces V)

theorem toCenter_center (c : S.center) : S.toCenter c = c :=
  Submodule.projectionOnto_apply_left _ c

theorem toCenter_eq_zero_iff (x : V) : S.toCenter x = 0 ↔ x ∈ S.relative :=
  Submodule.projectionOnto_apply_eq_zero_iff _

theorem sub_toCenter_mem (x : V) : x - (S.toCenter x : V) ∈ S.relative := by
  rw [← S.toCenter_eq_zero_iff, map_sub, S.toCenter_center, sub_self]

/-- If `a_{G⁰}` is the direct sum of the image and the kernel of `Ad(θ) − 1`, then
`a_M = a_M^G ⊕ a_G`. -/
theorem isCompl_arthurRelative_fixedSpace
    (hθ : IsCompl (LinearMap.range (S.theta.toLinearMap - 1))
      (LinearMap.ker (S.theta.toLinearMap - 1))) :
    IsCompl S.arthurRelative S.fixedSpace := by
  constructor
  · rw [Submodule.disjoint_def]
    rintro x hx ⟨c, hc, rfl⟩
    have hx' : S.toCenter (c : V) ∈ LinearMap.range (S.theta.toLinearMap - 1) := hx
    rw [S.toCenter_center] at hx'
    have h0 : c = 0 := (Submodule.disjoint_def.mp hθ.disjoint) c hx' hc
    simp [h0]
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    have hmem : S.toCenter x ∈ LinearMap.range (S.theta.toLinearMap - 1) ⊔
        LinearMap.ker (S.theta.toLinearMap - 1) := by
      rw [hθ.codisjoint.eq_top]
      exact Submodule.mem_top
    obtain ⟨r, hr, k, hk, hrk⟩ := Submodule.mem_sup.mp hmem
    have hx : x = (x - (S.toCenter x : V) + (r : V)) + (k : V) := by
      rw [← hrk, Submodule.coe_add]
      abel
    rw [hx]
    refine Submodule.add_mem_sup ?_ ⟨k, hk, rfl⟩
    show S.toCenter (x - (S.toCenter x : V) + (r : V)) ∈ LinearMap.range _
    rw [map_add, (S.toCenter_eq_zero_iff _).mpr (S.sub_toCenter_mem x), zero_add,
      S.toCenter_center]
    exact hr

variable {S}

theorem sub_one_center {w : V →ₗ[ℝ] V} (hw : S.IsWeylAction w) (c : S.center) :
    (w - 1) (c : V) = ((S.theta.toLinearMap - 1) c : S.center) := by
  simp [hw.2 c]

/-- `w − 1` kills `a_G`, since `w` acts on `a_{G⁰}` by `Ad(θ)`. -/
theorem fixedSpace_le_comap {w : V →ₗ[ℝ] V} (hw : S.IsWeylAction w) :
    S.fixedSpace ≤ S.fixedSpace.comap (w - 1) := by
  rintro _ ⟨c, hc, rfl⟩
  show (w - 1) (c : V) ∈ S.fixedSpace
  rw [sub_one_center hw c, LinearMap.mem_ker.mp hc, Submodule.coe_zero]
  exact Submodule.zero_mem _

theorem center_le_comap {w : V →ₗ[ℝ] V} (hw : S.IsWeylAction w) :
    S.center ≤ S.center.comap (w - 1) := by
  intro x hx
  have h := sub_one_center hw ⟨x, hx⟩
  change (w - 1) x = _ at h
  rw [Submodule.mem_comap, h]
  exact Subtype.property _

end TwistedLeviSpaces

open TwistedLeviSpaces in
theorem arthurMWDeterminant : ArthurMWDeterminantStatement.{u} := by
  intro V _ _ _ S w hw hθ
  refine ⟨S.isCompl_arthurRelative_fixedSpace hθ, fixedSpace_le_comap hw, center_le_comap hw, ?_⟩
  intro h₁ h₂ h₃ hF hC hK
  exact ⟨det_restrict_eq_quotientDet _ (S.isCompl_arthurRelative_fixedSpace hθ) h₁ hF,
    det_restrict_eq_quotientDet _ S.isCompl h₂ hC,
    det_restrict_eq_quotientDet _ hθ h₃ hK⟩

end Langlands.Stabilization.Conventions
