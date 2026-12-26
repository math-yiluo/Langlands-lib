import Langlands.Stabilization.Descent.DescentHasse

/-! # Local and global primitives of the simply connected cocycle -/

namespace Langlands.Stabilization.Descent

open Endoscopy.TwistedConjugacy Endoscopy.StableOrbit DescentInclusion

universe u v

section
variable {Γ B : Type u} [Group Γ] [Group B] [MulDistribMulAction Γ B]

private theorem boundary_prod_central (a b : B) (σ : Γ)
    (hb : boundary Γ b σ ∈ Subgroup.center B) :
    boundary Γ (a*b) σ = boundary Γ a σ * boundary Γ b σ := by
  calc
    _ = a * (boundary Γ b σ * (σ • a)⁻¹) := by
      simp only [boundary, smul_mul', mul_inv_rev, mul_assoc]
    _ = _ := by rw [← Subgroup.mem_center_iff.mp hb, ← mul_assoc]; rfl

private def centralProduct (c z : Cocycle Γ B)
    (hz : ∀ σ, z.val σ ∈ Subgroup.center B) : Cocycle Γ B :=
  ⟨fun σ => c.val σ * z.val σ, fun σ τ => by
    simp only [c.property, z.property, smul_mul', mul_assoc]
    rw [← mul_assoc (σ • _), Subgroup.mem_center_iff.mp (hz σ), mul_assoc]⟩

private theorem fixed_of_boundary_eq (y t : B)
    (h : ∀ σ : Γ, boundary Γ y σ = boundary Γ t σ) :
    ∃ a : fixedGroup Γ B, y = t * a.val := by
  refine ⟨⟨t⁻¹ * y, ?_⟩, by simp⟩
  intro σ
  rw [smul_mul', smul_inv']
  calc
    _ = t⁻¹ * boundary Γ t σ * (σ • y) := by unfold boundary; group
    _ = _ := by rw [← h]; unfold boundary; group

end

/-- MW VII.7.7(9)–(11) with the neutral-fibre Hasse principle as input. -/
theorem descentHasse : DescentHasseStatement.{u,v} := by
  intro Γ S A _ _ _ _ _ _ ι hi V P m x β κ γ α δ k g hinj hasse hδ hα hcomm hcent htriv
  let d : Cocycle Γ A := ⟨boundary Γ (m*x), fun σ τ => by
    simp only [boundary, mul_smul, smul_mul', smul_inv']; group⟩
  let e := centralProduct (centralProduct d κ (fun σ => (hcent σ).1)) γ
    (fun σ => (hcent σ).2)
  have he (σ : Γ) : e.val σ =
      m * boundary Γ x σ * κ.val σ * γ.val σ * (σ • m)⁻¹ := by
    change boundary Γ (m*x) σ * κ.val σ * γ.val σ = _
    rw [show boundary Γ (m*x) σ = m * boundary Γ x σ * (σ • m)⁻¹ by
      simp only [boundary, smul_mul', mul_inv_rev, mul_assoc]]
    rw [mul_assoc _ (σ • m)⁻¹, Subgroup.mem_center_iff.mp (hcent σ).1,
      ← mul_assoc, mul_assoc _ (σ • m)⁻¹, Subgroup.mem_center_iff.mp (hcent σ).2,
      ← mul_assoc]
  have hprod (σ : Γ) : ι (α σ * δ σ) = e.val σ := by
    rw [← (hcomm σ).1.eq, map_mul, hα, ← mul_assoc, ← mul_assoc,
      (hcomm σ).2.eq, hδ, he]
    have hz := (Subgroup.center A).mul_mem (hcent σ).1 (hcent σ).2
    rw [mul_assoc (boundary Γ x σ * β σ), mul_assoc (boundary Γ x σ),
      Subgroup.mem_center_iff.mp hz (β σ)]
    group
  let c : Cocycle Γ S := ⟨fun σ => α σ * δ σ, fun σ τ => by
    apply hinj
    rw [hprod, map_mul ι (α σ * δ σ), hi, hprod, hprod, e.property]⟩
  have hlc : IsLocallyConstant c.val := α.isLocallyConstant.mul δ.isLocallyConstant
  let t (v : V) := (P v).ev (m*x) * k v * g v
  have ht (v : V) (σ : (P v).Δ) : (P v).ev (ι (c.val ((P v).ρ σ))) =
      boundary (P v).Δ (t v) σ := by
    obtain ⟨hk, hg⟩ := htriv v
    have hu (τ : Γ) : ι (c.val τ) = boundary Γ (m*x) τ * κ.val τ * γ.val τ := hprod τ
    rw [hu, map_mul, map_mul, (hk σ).1, (hg σ).1]
    unfold t
    rw [boundary_prod_central _ _ _ (hg σ).2, boundary_prod_central _ _ _ (hk σ).2]
    simp only [boundary, map_mul, map_inv, (P v).equiv]
  refine ⟨c, hlc, fun σ => ⟨rfl, (hprod σ).trans (he σ)⟩, ht, ?_⟩
  let C : LocallyConstantH1 Γ S := ⟨Quotient.mk _ c, c, hlc, rfl⟩
  have hc : Quotient.mk (cohomologySetoid Γ S) c = neutral Γ S := by
    apply hasse C
    intro v
    refine Quotient.sound ⟨t v, fun σ => ?_⟩
    change 1 = (t v)⁻¹ * (P v).ev (ι (c.val ((P v).ρ σ))) * σ • t v
    rw [ht]; unfold boundary; group
  obtain ⟨Y, hY⟩ := Quotient.exact hc
  have hb (σ : Γ) : c.val σ = boundary Γ Y σ := by
    have h : 1 = Y⁻¹ * c.val σ * σ • Y := hY σ
    calc
      _ = Y * (Y⁻¹ * c.val σ * σ • Y) * (σ • Y)⁻¹ := by group
      _ = _ := by rw [← h, mul_one]; rfl
  refine ⟨Y, hb, fun v => fixed_of_boundary_eq _ (t v) (fun σ => ?_)⟩
  rw [← ht, hb]
  simp only [boundary, map_mul, map_inv, hi, (P v).equiv]

end Langlands.Stabilization.Descent
