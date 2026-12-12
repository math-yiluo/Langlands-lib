import Langlands.AbelianScheme.HomFiniteFreeFieldProof
import Langlands.AbelianScheme.PrimeToP
import Mathlib.RingTheory.Valuation.Integral

/-! # Integrality of prime-local abelian endomorphisms -/

noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial
open scoped TensorProduct

universe u w v

namespace Langlands.AbelianScheme

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k]
variable (A : AbelianScheme (Spec (CommRingCat.of k)))

local notation "Rp" => PrimeLocalIntegers p
local notation "rat" => PrimeLocalIntegers.toRat p

private theorem finite_primeLocalEndHom : Module.Finite Rp (HomP p A A) := by
  classical
  obtain ⟨s, hs⟩ := (homFiniteFreeField k A A).2.fg_top
  let t := s.image (homToHomP p)
  let M := Submodule.span Rp (t : Set (HomP p A A))
  have hmem (f : A ⟶ A) : homToHomP p f ∈ M := by
    have hf : f ∈ Submodule.span ℤ (s : Set (A ⟶ A)) := hs ▸ Submodule.mem_top
    induction hf using Submodule.span_induction with
    | mem g hg => exact Submodule.subset_span (Finset.mem_image_of_mem _ hg)
    | zero => rw [map_zero]; exact M.zero_mem
    | add f g _ _ hf hg => rw [map_add]; exact M.add_mem hf hg
    | smul a f _ hf => rw [map_smul]; exact M.toAddSubgroup.zsmul_mem hf a
  refine ⟨⟨t, eq_top_iff.mpr ?_⟩⟩
  intro x hxTop
  clear hxTop
  change x ∈ M
  induction x using TensorProduct.inductionOn with
  | tmul r f =>
    have h : r ⊗ₜ[ℤ] f = r • homToHomP p f := by
      simp [TensorProduct.smul_tmul']
    rw [h]
    exact M.smul_mem r (hmem f)
  | add x y hx hy => exact M.add_mem hx hy

private theorem isIntegral_endP (x : EndP p A) : IsIntegral Rp x := by
  let _ := finite_primeLocalEndHom (p := p) A
  let _ : Module.Finite Rp (EndP p A) := Module.Finite.equiv
    (End.linearEquiv (R := Rp) (X := CoefficientExtension.of (R := Rp) A)).symm
  exact IsIntegral.of_finite Rp x

/-- The rational endomorphism satisfies a monic polynomial with
coefficients in the prime-local integers. -/
def HasPrimeLocalMonicAnnihilator (x : End0 A) : Prop :=
  ∃ P : Rp[X], P.Monic ∧ aeval x (P.map rat) = 0

theorem exists_monic_endPToEnd0_annihilator (x : EndP p A) :
    HasPrimeLocalMonicAnnihilator (p := p) A (endPToEnd0 p A x) := by
  obtain ⟨P, hP, h⟩ := isIntegral_endP A x
  have hs : (endPToEnd0 p A).comp (algebraMap Rp (EndP p A)) =
      (algebraMap ℚ (End0 A)).comp rat :=
    RingHom.ext (endPToEnd0_algebraMap p A)
  have he := congrArg (endPToEnd0 p A) h
  rw [map_zero, Polynomial.hom_eval₂, hs] at he
  exact ⟨P, hP, by rw [aeval_def, Polynomial.eval₂_map]; exact he⟩

variable {A}
variable {Ω : Type w} [Field Ω] [Algebra ℚ Ω]

/-- A character of a rational subalgebra containing a prime-local
endomorphism sends it to a root of a monic prime-local polynomial. -/
theorem exists_monic_endPToEnd0_character_annihilator (H : Subalgebra ℚ (End0 A))
    (ψ : H →ₐ[ℚ] Ω) (x : EndP p A) (hx : endPToEnd0 p A x ∈ H) :
    ∃ P : Rp[X], P.Monic ∧
      P.eval₂ ((algebraMap ℚ Ω).comp rat) (ψ ⟨endPToEnd0 p A x, hx⟩) = 0 := by
  obtain ⟨P, hP, h⟩ := exists_monic_endPToEnd0_annihilator A x
  let y : H := ⟨endPToEnd0 p A x, hx⟩
  have hy : aeval y (P.map rat) = 0 := by
    apply Subtype.val_injective (p := (· ∈ H))
    change H.val (aeval y (P.map rat)) = H.val 0
    rw [map_zero, ← Polynomial.aeval_algHom_apply]
    exact h
  have hψ := congrArg ψ hy
  rw [map_zero, ← Polynomial.aeval_algHom_apply, aeval_def, Polynomial.eval₂_map] at hψ
  exact ⟨P, hP, hψ⟩

variable {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀] (ν : Valuation Ω Γ₀)

/-- In a valuation admitting the prime-local integers, a character takes
each prime-local endomorphism in its domain to a bounded element. -/
theorem valuation_character_endPToEnd0_le_one
    (hv : ∀ a : Rp, ν (algebraMap ℚ Ω (rat a)) ≤ 1) (H : Subalgebra ℚ (End0 A))
    (ψ : H →ₐ[ℚ] Ω) (x : EndP p A) (hx : endPToEnd0 p A x ∈ H) :
    ν (ψ ⟨endPToEnd0 p A x, hx⟩) ≤ 1 := by
  obtain ⟨P, hP, hroot⟩ := exists_monic_endPToEnd0_character_annihilator H ψ x hx
  let r := (algebraMap ℚ Ω).comp rat
  have hv' : ∀ a : Rp, r a ∈ ν.integer := hv
  let r' : Rp →+* ν.integer := r.codRestrict ν.integer hv'
  have hr : (algebraMap ν.integer Ω).comp r' = r := RingHom.ext fun _ => rfl
  have hi : IsIntegral ν.integer (ψ ⟨endPToEnd0 p A x, hx⟩) := by
    exact ⟨P.map r', hP.map r', by rw [Polynomial.eval₂_map, hr]; exact hroot⟩
  exact (Valuation.integer.integers ν).isIntegral_iff_v_le_one.mp hi

/-- A prime-local automorphism has valuation one under every algebra
character defined on its image and the image of its inverse. -/
theorem valuation_character_endPToEnd0_unit
    (hv : ∀ a : Rp, ν (algebraMap ℚ Ω (rat a)) ≤ 1) (H : Subalgebra ℚ (End0 A))
    (ψ : H →ₐ[ℚ] Ω) (x : (EndP p A)ˣ)
    (hx : endPToEnd0 p A (x : EndP p A) ∈ H)
    (hx' : endPToEnd0 p A (↑x⁻¹ : EndP p A) ∈ H) :
    ν (ψ ⟨_, hx⟩) = 1 := by
  let y : H := ⟨_, hx⟩
  let z : H := ⟨_, hx'⟩
  have hy : ν (ψ y) ≤ 1 := valuation_character_endPToEnd0_le_one (p := p) ν hv H ψ x hx
  have hz : ν (ψ z) ≤ 1 :=
    valuation_character_endPToEnd0_le_one (p := p) ν hv H ψ (↑(x⁻¹) : EndP p A) hx'
  have h : y * z = 1 := by
    apply Subtype.val_injective (p := (· ∈ H))
    change endPToEnd0 p A (x : EndP p A) * endPToEnd0 p A (↑x⁻¹ : EndP p A) = 1
    rw [← map_mul, Units.mul_inv, map_one]
  have hprod := congrArg (fun t : H => ν (ψ t)) h
  simp only [map_mul, map_one] at hprod
  exact le_antisymm hy (hprod.symm.le.trans (mul_le_of_le_one_right' hz))

end Langlands.AbelianScheme
