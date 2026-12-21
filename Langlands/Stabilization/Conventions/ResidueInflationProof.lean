import Langlands.Stabilization.Conventions.ResidueInflation
import Mathlib.Tactic.Group

/-! # Comparing representatives under residue inflation -/

noncomputable section

namespace Langlands.Stabilization.Conventions

open Endoscopy Endoscopy.Generic Endoscopy.Parameter Endoscopy.Data
open Weil.Local.SepClosed

universe u

section Change

variable {Γ : Type u} [Group Γ] {L : MatrixLGroup Γ}

private theorem boundary_mul {z y : ComplexGL L.n} (hz : z ∈ center L) (hy : y ∈ center L)
    {x : ComplexGL L.n × Γ} (hx : x ∈ L.group) :
    z * (x.1 * z⁻¹ * x.1⁻¹) * (y * (x.1 * y⁻¹ * x.1⁻¹)) =
      y * z * (x.1 * (y * z)⁻¹ * x.1⁻¹) := by
  have hm : x.1 * z⁻¹ * x.1⁻¹ ∈ L.dual := by
    have hz' : (z, (1 : Γ)) ∈ L.group := hz.1
    have h := L.group.mul_mem (L.group.mul_mem hx (L.group.inv_mem hz')) (L.group.inv_mem hx)
    change (x.1 * z⁻¹ * x.1⁻¹, (1 : Γ)) ∈ L.group
    change (x.1 * z⁻¹ * x.1⁻¹, x.2 * (1 : Γ)⁻¹ * x.2⁻¹) ∈ L.group at h
    simpa using h
  have hc : z * (x.1 * z⁻¹ * x.1⁻¹) * y = y * (z * (x.1 * z⁻¹ * x.1⁻¹)) :=
    hy.2 _ (L.dual.mul_mem hz.1 hm)
  rw [← mul_assoc _ y, hc]
  group

private theorem change_trans {a b c : Γ → ComplexGL L.n}
    (hab : Cohomologous L a b) (hbc : Cohomologous L b c) : Cohomologous L a c := by
  obtain ⟨z,hz,h⟩ := hab
  obtain ⟨y,hy,h'⟩ := hbc
  refine ⟨y*z, (center L).mul_mem hy hz, fun x hx => ?_⟩
  rw [h' x hx, h x hx, mul_assoc, boundary_mul hz hy hx]

private theorem change_symm {a b : Γ → ComplexGL L.n}
    (hab : Cohomologous L a b) : Cohomologous L b a := by
  obtain ⟨z,hz,h⟩ := hab
  have hz' := (center L).inv_mem hz
  refine ⟨z⁻¹, hz', fun x hx => ?_⟩
  rw [h x hx, mul_assoc, boundary_mul hz hz' hx]
  simp

end Change

variable {W Γ : Type u} [Group W] [Group Γ] [TopologicalSpace W] [TopologicalSpace Γ]
  (π : W →ₜ* Γ) (L : MatrixLGroup Γ)

private theorem pullback_center : center (residuePullback π L) = center L := by
  have hd : (residuePullback π L).dual = L.dual := by
    ext z
    change (z, π 1) ∈ L.group ↔ (z, (1 : Γ)) ∈ L.group
    rw [map_one]
  unfold center
  rw [hd]
  rfl

theorem inflate_cocycle (b : Γ → ComplexGL L.n) (hb : IsCocycle L b) :
    IsCocycle (residuePullback π L) (b ∘ π) ∧ inInflationImage π L (b ∘ π) := by
  have h : IsCocycle (residuePullback π L) (b ∘ π) := by
    refine ⟨hb.1.comp π.continuous, fun w => ?_, fun x hx w => ?_⟩
    · rw [pullback_center]
      exact hb.2.1 _
    · let g : ComplexGL L.n := x.1
      change b (π (x.2 * w)) = b (π x.2) * (g * b (π w) * g⁻¹)
      rw [map_mul]
      exact hb.2.2 (x.1, π x.2) hx (π w)
  exact ⟨h, h, b, hb, 1, Subgroup.one_mem _, fun x _ => by simp; rfl⟩

private theorem inertia_kernel (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (w : localWeilGroup F (AlgebraicClosure F))
    (hw : w ∈ localInertia F (AlgebraicClosure F)) : weilResidue F w = 1 := by
  have he : localResidueDegree F (AlgebraicClosure F) (localProjection F (AlgebraicClosure F) w) =
      Weil.frobenius (localDegree F (AlgebraicClosure F) w) := w.property
  change localDegree F (AlgebraicClosure F) w = 1 at hw
  rw [hw, map_one] at he
  exact (Galois.FiniteField.profiniteEquivalence (localResidueField F)).map_eq_one_iff.mp he

theorem residueInflation : ResidueInflationStatement.{u} := by
  constructor
  · intro W Γ _ _ _ _ π L
    refine ⟨inflate_cocycle π L, ?_, ?_⟩
    · rintro b c ⟨z,hz,h⟩
      refine ⟨z, ?_, fun x hx => h (x.1, π x.2) hx⟩
      rw [pullback_center]
      exact hz
    · intro a a' ha ha' h
      constructor
      · rintro ⟨_, b, hb, hc⟩
        exact ⟨ha', b, hb, change_trans hc h⟩
      · rintro ⟨_, b, hb, hc⟩
        exact ⟨ha, b, hb, change_trans hc (change_symm h)⟩
  · intro F _ _ _ _ L
    constructor
    · exact (inflate_cocycle (weilResidue F) L 1
        ⟨continuous_const, fun _ => (center L).one_mem, fun x _ w => by simp⟩).2
    · rintro a ⟨_, b, hb, z, _, h⟩ w hw
      have hi := inertia_kernel F w hw
      have hx : ((1, w) : ComplexGL L.n × _) ∈ (residuePullback (weilResidue F) L).group := by
        change (1, weilResidue F w) ∈ L.group
        rw [hi]
        exact L.group.one_mem
      have hb1 := hb.2.2 1 L.group.one_mem 1
      have h1 : b 1 = 1 := by simpa using hb1.symm
      have heq := h (1,w) hx
      simp only [one_mul, inv_one, mul_one, mul_inv_cancel] at heq
      change a w = b (weilResidue F w) at heq
      rwa [hi, h1] at heq

end Langlands.Stabilization.Conventions
