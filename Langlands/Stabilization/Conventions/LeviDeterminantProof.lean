import Langlands.Stabilization.Conventions.LeviDeterminantStatement
import Langlands.BaseChange.Unitary.SimilitudeOrbitalDescent.DeterminantSplitting

/-! # Proof of the comparison of Arthur's and Kottwitz–Shelstad's determinants

The auxiliary lemmas are private to this module; the public result is `arthurKSDeterminant`. -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.Conventions

universe u

namespace TwistedLeviSpaces

variable {V : Type u} [AddCommGroup V] [Module ℝ V] (S : TwistedLeviSpaces V)

/-- The projection `a_M → a_{G⁰}` is the identity on `a_{G⁰}`. -/
private theorem toCenter_center (c : S.center) : S.toCenter c = c :=
  Submodule.projectionOnto_apply_left _ c

/-- The null space of the projection `a_M → a_{G⁰}` is `a_M^{G⁰}`. -/
private theorem toCenter_eq_zero_iff (x : V) : S.toCenter x = 0 ↔ x ∈ S.relative :=
  Submodule.projectionOnto_apply_eq_zero_iff _

private theorem sub_toCenter_mem (x : V) : x - (S.toCenter x : V) ∈ S.relative := by
  rw [← toCenter_eq_zero_iff, map_sub, toCenter_center, sub_self]

private theorem thetaRelative_le_center : S.thetaRelative ≤ S.center := by
  rintro _ ⟨c, -, rfl⟩
  exact c.2

/-- Arthur's `a_M^G` is `a_M^{G⁰} ⊔ a_{G⁰}^G`. -/
private theorem arthurRelative_eq_sup : S.arthurRelative = S.relative ⊔ S.thetaRelative := by
  apply le_antisymm
  · intro x hx
    have hx' : S.toCenter x ∈ LinearMap.range (S.theta.toLinearMap - 1) := hx
    have h : x = (x - (S.toCenter x : V)) + (S.toCenter x : V) := by abel
    rw [h]
    exact Submodule.add_mem_sup (sub_toCenter_mem S x) ⟨S.toCenter x, hx', rfl⟩
  · apply sup_le
    · intro x hx
      show S.toCenter x ∈ LinearMap.range (S.theta.toLinearMap - 1)
      rw [(toCenter_eq_zero_iff S x).mpr hx]
      exact Submodule.zero_mem _
    · rintro _ ⟨c, hc, rfl⟩
      show S.toCenter (c : V) ∈ LinearMap.range (S.theta.toLinearMap - 1)
      rw [toCenter_center]
      exact hc

private theorem disjoint_relative_thetaRelative : Disjoint S.relative S.thetaRelative :=
  S.isCompl.disjoint.mono_right (thetaRelative_le_center S)

variable {S}

/-- On `a_{G⁰}`, `w − 1` acts as `Ad(θ) − 1`. -/
private theorem sub_one_center {w : V →ₗ[ℝ] V} (hw : S.IsWeylAction w) (c : S.center) :
    (w - 1) (c : V) = ((S.theta.toLinearMap - 1) c : S.center) := by
  simp [hw.2 c]

private theorem sub_one_relative {w : V →ₗ[ℝ] V} (hw : S.IsWeylAction w) :
    ∀ x ∈ S.relative, (w - 1) x ∈ S.relative := fun x hx => by
  simpa using S.relative.sub_mem (hw.1 x hx) hx

private theorem sub_one_thetaRelative {w : V →ₗ[ℝ] V} (hw : S.IsWeylAction w) :
    ∀ x ∈ S.thetaRelative, (w - 1) x ∈ S.thetaRelative := by
  rintro _ ⟨c, -, rfl⟩
  exact ⟨(S.theta.toLinearMap - 1) c, LinearMap.mem_range_self _ c, (sub_one_center hw c).symm⟩

private theorem sub_one_sup {w : V →ₗ[ℝ] V} (hw : S.IsWeylAction w) :
    ∀ x ∈ S.relative ⊔ S.thetaRelative, (w - 1) x ∈ S.relative ⊔ S.thetaRelative := by
  intro x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact Submodule.add_mem_sup (sub_one_relative hw y hy) (sub_one_thetaRelative hw z hz)

private theorem sub_one_arthurRelative {w : V →ₗ[ℝ] V} (hw : S.IsWeylAction w) :
    ∀ x ∈ S.arthurRelative, (w - 1) x ∈ S.arthurRelative := by
  rw [arthurRelative_eq_sup]
  exact sub_one_sup hw

/-- On `a_{G⁰}^G`, the endomorphism `w − 1` is `Ad(θ) − 1` on the image of `Ad(θ) − 1`. -/
private theorem det_thetaRelative {w : V →ₗ[ℝ] V} (hw : S.IsWeylAction w)
    (h₃ : ∀ x ∈ S.thetaRelative, (w - 1) x ∈ S.thetaRelative)
    (h₄ : ∀ x ∈ LinearMap.range (S.theta.toLinearMap - 1),
      (S.theta.toLinearMap - 1) x ∈ LinearMap.range (S.theta.toLinearMap - 1)) :
    LinearMap.det ((w - 1).restrict h₃) =
      LinearMap.det ((S.theta.toLinearMap - 1).restrict h₄) := by
  let R := LinearMap.range (S.theta.toLinearMap - 1)
  let e : R ≃ₗ[ℝ] ↥S.thetaRelative :=
    Submodule.equivMapOfInjective S.center.subtype S.center.injective_subtype R
  have key : ∀ y : R, (w - 1).restrict h₃ (e y) = e ((S.theta.toLinearMap - 1).restrict h₄ y) := by
    intro y
    apply Subtype.ext
    exact sub_one_center hw (y : S.center)
  calc LinearMap.det ((w - 1).restrict h₃)
      = LinearMap.det ((e : R →ₗ[ℝ] ↥S.thetaRelative) ∘ₗ
          (S.theta.toLinearMap - 1).restrict h₄ ∘ₗ
            (e.symm : ↥S.thetaRelative →ₗ[ℝ] R)) := by
        congr 1
        apply LinearMap.ext
        intro x
        obtain ⟨y, rfl⟩ := e.surjective x
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
        exact key y
    _ = _ := LinearMap.det_conj _ e

end TwistedLeviSpaces

open TwistedLeviSpaces in
/-- Arthur's determinant `det(w − 1)` on `a_M^G` is the product of Kottwitz–Shelstad's
determinant on `a_M^{G⁰}` and `det(Ad(θ) − 1)` on `a_{G⁰}^G`. -/
theorem arthurKSDeterminant : ArthurKSDeterminantStatement.{u} := by
  intro V _ _ _ S w hw
  refine ⟨arthurRelative_eq_sup S, disjoint_relative_thetaRelative S,
    sub_one_arthurRelative hw, sub_one_thetaRelative hw, fun h₁ h₂ h₃ h₄ => ⟨?_, ?_⟩⟩
  · rw [Langlands.BaseChange.Unitary.det_restrict_congr (w - 1) (arthurRelative_eq_sup S) h₁
      (sub_one_sup hw)]
    exact Langlands.BaseChange.Unitary.det_restrict_sup (w - 1)
      (disjoint_relative_thetaRelative S) h₂ h₃ (sub_one_sup hw)
  · exact det_thetaRelative hw h₃ h₄

end Langlands.Stabilization.Conventions
