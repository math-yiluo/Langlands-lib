import Langlands.Stabilization.Descent.DescentPrimitive

/-! # From the comparison of actions to the geometric factorization -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Endoscopy.TwistedConjugacy Endoscopy.StableOrbit Endoscopy.LocalDuality

universe u

namespace DescentPrimitive

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] (P : DescentPrimitive Γ)

private theorem twists (hc : P.Comparison) (σ : Γ) (b : P.B) :
    P.j (P.Y σ * (σ • b) * (P.Y σ)⁻¹) =
      boundary Γ P.g σ * (σ • P.j b) * (boundary Γ P.g σ)⁻¹ := by
  rw [map_mul, map_mul, map_inv, hc.1 σ b, (hc.2.1 σ).1]
  simp only [Y, map_mul, map_inv]
  group

private theorem central (hp : P.Points) (hc : P.Comparison) (σ τ : Γ) :
    P.Y σ * σ • P.Y τ * (P.Y (σ * τ))⁻¹ ∈ Subgroup.center P.B := by
  have compose (b : P.B) :
      P.j (P.Y σ * (σ • (P.Y τ * (τ • b) * (P.Y τ)⁻¹)) * (P.Y σ)⁻¹) =
        P.j (P.Y (σ * τ) * ((σ * τ) • b) * (P.Y (σ * τ))⁻¹) := by
    rw [P.twists hc, P.twists hc, P.twists hc]
    simp only [boundary, smul_mul', smul_inv', mul_smul]
    group
  obtain ⟨_, _, _, _, _, detect, _⟩ := hp
  apply detect
  intro b
  have h := compose ((σ * τ)⁻¹ • ((P.Y (σ * τ))⁻¹ * b * P.Y (σ * τ)))
  rw [smul_mul' σ, smul_mul' σ, smul_inv' σ, ← mul_smul σ τ, smul_inv_smul] at h
  let z := P.Y σ * σ • P.Y τ * (P.Y (σ * τ))⁻¹
  have he : P.j (z * b * z⁻¹) = P.j b := by
    calc
      _ = _ := congrArg P.j (show z * b * z⁻¹ = P.Y σ *
        (σ • P.Y τ * ((P.Y (σ * τ))⁻¹ * b * P.Y (σ * τ)) * (σ • P.Y τ)⁻¹) * (P.Y σ)⁻¹ by
          unfold z; group)
      _ = _ := h
      _ = _ := by apply congrArg P.j; group
  rw [map_mul, map_mul, map_inv, mul_inv_eq_iff_eq_mul] at he
  exact he

private theorem geometric_defect (hc : P.Comparison) (σ τ : Γ) :
    P.Y σ * σ • P.Y τ * (P.Y (σ * τ))⁻¹ ∈ P.geometric := by
  have h := P.geometric.inv_mem (hc.2.2 σ τ)
  convert h using 1
  simp only [Y, boundary, smul_mul', smul_inv', mul_smul]
  group

private theorem quotient_cocycle (hp : P.Points)
    (hd : ∀ σ τ, P.Y σ * σ • P.Y τ * (P.Y (σ * τ))⁻¹ ∈ Subgroup.center P.B ⊓ P.geometric) :
    ∃ c : Cocycle Γ P.C, IsLocallyConstant c.val ∧ ∀ σ, c.val σ = P.p (P.Y σ) := by
  obtain ⟨_,he,hk,_⟩ := hp
  have h (σ τ : Γ) : P.p (P.Y (σ * τ)) = P.p (P.Y σ) * σ • P.p (P.Y τ) := by
    have h' := hd σ τ
    rw [← hk, MonoidHom.mem_ker, map_mul, map_mul, map_inv, he, mul_inv_eq_one] at h'
    exact h'.symm
  refine ⟨⟨fun σ => P.p (P.Y σ), h⟩, ?_, fun _ => rfl⟩
  change IsLocallyConstant fun σ => P.p (P.Y σ)
  simp only [Y, boundary, map_mul, map_inv, he]
  exact (P.β.isLocallyConstant.comp (fun b => (P.p b)⁻¹)).mul
    ((P.quotient.lc (P.p P.x)).comp fun b => P.p P.x * b⁻¹)

private theorem lift_cochain (hp : P.Points) (hpr : P.Principles)
    (c : Cocycle Γ P.C) (hl : IsLocallyConstant c.val) (he : ∀ σ, c.val σ = P.p (P.Y σ)) :
    ∃ a, ∀ σ : Γ, a⁻¹ * P.Y σ * σ • a ∈ P.geometric := by
  obtain ⟨w, hw⟩ := hpr.1 (lcClass c hl)
  obtain ⟨z,_,hz⟩ := w.property
  have hq : Quotient.mk (cohomologySetoid Γ P.C) c =
      Quotient.mk _ (mapCocycle P.quotient.j P.quotient.equivariant z) := by
    have h := congrArg Subtype.val hw.symm
    change Quotient.mk _ c = mapH1 P.quotient.j P.quotient.equivariant w.val at h
    rw [← hz] at h
    exact h
  obtain ⟨a',ha⟩ := Quotient.exact hq
  obtain ⟨surj, equiv, _, geometric, _⟩ := hp
  obtain ⟨a, rfl⟩ := surj a'
  refine ⟨a,fun σ => (geometric _).mp ⟨z.val σ,?_⟩⟩
  rw [map_mul, map_mul, map_inv, equiv, ← he]
  exact ha σ

private theorem lift_boundary (hp : P.Points) (hc : P.Comparison) (a : P.B)
    (ha : ∀ σ : Γ, a⁻¹ * P.Y σ * σ • a ∈ P.geometric) (σ : Γ) :
    ∃ b ∈ P.geometric, boundary Γ ((P.j a)⁻¹ * P.g) σ = P.j b * P.u σ := by
  obtain ⟨_, _, _, _, _, _, hx₀, stable⟩ := hp
  have hx : boundary Γ P.x σ ∈ P.geometric :=
    P.geometric.mul_mem hx₀ (P.geometric.inv_mem (stable σ _ hx₀))
  refine ⟨_,P.geometric.mul_mem (ha σ) (P.geometric.inv_mem hx),?_⟩
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, hc.1 σ a, (hc.2.1 σ).1]
  simp only [Y, map_mul, map_inv, boundary, smul_mul', smul_inv']
  group

end DescentPrimitive

private theorem factor_neutral {Γ S A : Type u} [Group Γ] [TopologicalSpace Γ]
    [Group S] [Group A] [MulDistribMulAction Γ S] [MulDistribMulAction Γ A]
    (D : DescentInclusion Γ S A) (hker : ∀ c ∈ D.kernelSet, c.val = neutral Γ S)
    (y : D.Y) : ∃ (r : S) (h : fixedGroup Γ A), y.val = D.j r * h.val := by
  have he (σ : Γ) : D.j ((D.cocycle y).val σ) = boundary Γ y.val σ := (y.property σ).choose_spec
  have hn : Quotient.mk (cohomologySetoid Γ S) (D.cocycle y) = neutral Γ S := by
    apply hker (D.invClass y)
    refine Quotient.sound ⟨y.val, fun σ => ?_⟩
    change 1 = y.val⁻¹ * D.j ((D.cocycle y).val σ) * σ • y.val
    rw [he]; unfold boundary; group
  obtain ⟨r,hr⟩ := Quotient.exact hn
  have hf : (D.j r)⁻¹ * y.val ∈ fixedGroup Γ A := by
    intro σ
    have ht : 1 = r⁻¹ * (D.cocycle y).val σ * σ • r := hr σ
    have hu := congrArg D.j ht
    rw [map_one, map_mul, map_mul, map_inv, he, D.equivariant, boundary] at hu
    rw [smul_mul', smul_inv']
    calc
      _ = 1 * ((σ • D.j r)⁻¹ * σ • y.val) := by rw [one_mul]
      _ = _ := by rw [hu]; group
  exact ⟨r, ⟨_,hf⟩, (mul_inv_cancel_left _ _).symm⟩

/-- The central quotient and ambient pointed cohomology steps in VII.6.9. -/
theorem descentPrimitive : DescentPrimitiveStatement.{u} := by
  intro Γ _ _ P hp hc
  have hd (σ τ : Γ) : P.Y σ * σ • P.Y τ * (P.Y (σ * τ))⁻¹ ∈
      Subgroup.center P.B ⊓ P.geometric := ⟨P.central hp hc σ τ, P.geometric_defect hc σ τ⟩
  obtain ⟨c,hl,he⟩ := P.quotient_cocycle hp hd
  refine ⟨hd, ⟨c,hl,he⟩, fun hpr => ?_⟩
  obtain ⟨a,ha⟩ := P.lift_cochain hp hpr c hl he
  have hb := P.lift_boundary hp hc a ha
  have hy : (P.j a)⁻¹ * P.g ∈ P.ambient.Y := by
    intro σ
    obtain ⟨b,hb',h⟩ := hb σ
    rw [h]
    obtain ⟨_, _, _, _, geometric, _⟩ := hp
    exact P.ambient.j.range.mul_mem (geometric _ hb') (hc.2.1 σ).2
  obtain ⟨r,h,hr⟩ := factor_neutral P.ambient hpr.2 ⟨_,hy⟩
  change (P.j a)⁻¹ * P.g = P.ambient.j r * h.val at hr
  refine ⟨a,r,h,by rw [mul_assoc, ← hr, mul_inv_cancel_left],fun σ => ⟨ha σ,hb σ,?_⟩⟩
  obtain ⟨b,hb',hσ⟩ := hb σ
  refine ⟨b⁻¹,P.geometric.inv_mem hb',?_⟩
  have hh : σ • h.val = h.val := h.property σ
  rw [hr, boundary, smul_mul', hh] at hσ
  rw [map_inv]
  calc
    _ = (P.j b)⁻¹ * (P.j b * P.u σ) * (σ • P.ambient.j r) * (P.ambient.j r)⁻¹ := by group
    _ = _ := by rw [← hσ]; group

end Langlands.Stabilization.Descent
