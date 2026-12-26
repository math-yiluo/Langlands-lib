import Langlands.Endoscopy.Real.RealEllipticOrdinary
import Langlands.Endoscopy.TwistedConjugacy

/-! # Ordinary elliptic cycles as Galois cocycles in a point centralizer -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.EllipticCohomology.Ordinary

open TwistedConjugacy (Cocycle cohomologySetoid)

local notation "Γ" => ℂ ≃ₐ[ℝ] ℂ

theorem gal_cases (τ : Γ) : τ = 1 ∨ τ = Complex.conjAe := by
  rcases Complex.real_algHom_eq_id_or_conj τ.toAlgHom with h | h
  · exact Or.inl (DFunLike.ext _ _ fun x => DFunLike.congr_fun h x)
  · exact Or.inr (DFunLike.ext _ _ fun x => DFunLike.congr_fun h x)

theorem conjugation_ne_one : Complex.conjAe ≠ (1 : Γ) := by
  intro h
  have hi := congrArg (fun f : Γ => (f Complex.I).im) h
  norm_num at hi

theorem conjugation_square : (Complex.conjAe : Γ) * Complex.conjAe = 1 := by
  ext z
  simp

variable {m : ℕ} {C : Type*} [Group C] [MulDistribMulAction (ℂ ≃ₐ[ℝ] ℂ) C]
  (e : Points m ≃* C) (he : ∀ u, Complex.conjAe • e u = e (sigma m u))

theorem cocycle_one (z : Cocycle (ℂ ≃ₐ[ℝ] ℂ) C) : z.val 1 = 1 := by
  have h := z.property 1 1
  rw [one_mul,one_smul] at h
  exact mul_eq_left.mp h.symm

theorem cocycle_ext {z w : Cocycle (ℂ ≃ₐ[ℝ] ℂ) C}
    (h : z.val Complex.conjAe = w.val Complex.conjAe) : z = w := by
  refine Subtype.ext (funext fun τ => ?_)
  rcases gal_cases τ with rfl | rfl
  · rw [cocycle_one,cocycle_one]
  · exact h

/-- Extend a torus cycle to the unique Galois cocycle with the prescribed value
at complex conjugation in the given equivariant chart. -/
def cocycleEquiv (he : ∀ u, Complex.conjAe • e u = e (sigma m u)) :
    cycles m ≃ Cocycle (ℂ ≃ₐ[ℝ] ℂ) C where
  toFun p := ⟨fun τ => if τ = 1 then 1 else e p.val,by
    intro τ υ
    rcases gal_cases τ with rfl | rfl
    · simp
    rcases gal_cases υ with rfl | rfl
    · simp
    simp only [conjugation_square,ite_eq_left,ite_eq_right conjugation_ne_one,he,
      ← map_mul,mem_cycles.mp p.property,map_one]⟩
  invFun z := ⟨e.symm (z.val Complex.conjAe),by
    apply mem_cycles.mpr
    apply e.injective
    rw [map_mul,map_one,← he,e.apply_symm_apply,← z.property,conjugation_square,cocycle_one]⟩
  left_inv p := by
    apply Subtype.ext
    change e.symm (if Complex.conjAe = (1 : Γ) then 1 else e p.val) = p.val
    rw [ite_eq_right conjugation_ne_one,e.symm_apply_apply]
  right_inv z := by
    apply cocycle_ext
    change (if Complex.conjAe = (1 : Γ) then 1 else e (e.symm (z.val Complex.conjAe))) = _
    rw [ite_eq_right conjugation_ne_one,e.apply_symm_apply]

include he

theorem cocycleEquiv_conj (p : cycles m) :
    (cocycleEquiv e he p).val Complex.conjAe = e p.val := ite_eq_right conjugation_ne_one

theorem cohomologous_iff (p q : cycles m) :
    (cohomologySetoid (ℂ ≃ₐ[ℝ] ℂ) C).r (cocycleEquiv e he p) (cocycleEquiv e he q) ↔
      classOf m p = classOf m q := by
  rw [eq_comm,classOf_eq]
  have h (u : Points m) :
      (cocycleEquiv e he q).val Complex.conjAe =
        (e u)⁻¹ * (cocycleEquiv e he p).val Complex.conjAe * Complex.conjAe • e u ↔
      q.val / p.val = sigma m u / u := by
    rw [cocycleEquiv_conj,cocycleEquiv_conj,he,← map_inv,← map_mul,← map_mul,e.injective.eq_iff,
      div_eq_iff_eq_mul,div_eq_mul_inv,mul_comm (sigma m u),mul_right_comm]
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨u,rfl⟩ := e.surjective x
    exact ⟨u,(h u).mp (hx _)⟩
  · rintro ⟨u,hu⟩
    refine ⟨e u,fun τ => ?_⟩
    rcases gal_cases τ with rfl | rfl
    · rw [cocycle_one,cocycle_one,one_smul,mul_one,inv_mul_cancel]
    · exact (h u).mpr hu

/-- Ordinary cohomology in torus coordinates agrees with the pointed set of
Galois cohomology classes used in rational orbit parametrization. -/
def galoisEquiv (he : ∀ u, Complex.conjAe • e u = e (sigma m u)) :
    H1 m ≃ TwistedConjugacy.H1 (ℂ ≃ₐ[ℝ] ℂ) C :=
  Quotient.congr (cocycleEquiv e he) fun p q => by
    rw [cohomologous_iff,← Quotient.eq]
    rfl

theorem galoisEquiv_classOf (p : cycles m) :
    galoisEquiv e he (classOf m p) = Quotient.mk _ (cocycleEquiv e he p) := rfl

theorem galoisEquiv_one : galoisEquiv e he 1 = TwistedConjugacy.neutral (ℂ ≃ₐ[ℝ] ℂ) C := by
  rw [← map_one (classOf m),galoisEquiv_classOf,TwistedConjugacy.neutral]
  apply congrArg (Quotient.mk _)
  apply cocycle_ext
  rw [cocycleEquiv_conj]
  exact map_one e

end Langlands.Endoscopy.Real.EllipticCohomology.Ordinary
