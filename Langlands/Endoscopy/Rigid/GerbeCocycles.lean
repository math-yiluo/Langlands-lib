import Langlands.Endoscopy.Rigid.GerbeStatement

/-! # Products and inverses of cocycles and characteristic zero for local invariants -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local

universe u

section TwoCocycle

variable {Γ A : Type*} [Group Γ] [TopologicalSpace Γ] [CommGroup A] [MulDistribMulAction Γ A]

theorem IsTwoCocycle.mul {c c' : Γ → Γ → A} (hc : IsTwoCocycle c) (hc' : IsTwoCocycle c') :
    IsTwoCocycle fun σ τ => c σ τ * c' σ τ := by
  refine ⟨hc.1.mul hc'.1, fun σ τ ρ => ?_⟩
  rw [smul_mul', mul_mul_mul_comm, hc.2, hc'.2, mul_mul_mul_comm]

theorem IsTwoCocycle.inv {c : Γ → Γ → A} (hc : IsTwoCocycle c) :
    IsTwoCocycle fun σ τ => (c σ τ)⁻¹ := by
  refine ⟨hc.1.inv, fun σ τ ρ => ?_⟩
  rw [smul_inv', ← mul_inv, hc.2, mul_inv]

end TwoCocycle

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
variable [IsSepClosure F K] {inv : cohomology (unitsModule F K) 2 → RationalModIntegers}

/-- A field with a local invariant has characteristic zero. -/
theorem IsLocalInvariant.charZero_base (hinv : IsLocalInvariant F K inv) : CharZero F := by
  cases hinv with
  | nonarchimedean v t hF h0 => exact h0
  | archimedean hF =>
    rcases hF with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · exact e.toRingHom.charZero
    · exact e.toRingHom.charZero

/-- The separable closure of a field with a local invariant has characteristic zero. -/
theorem IsLocalInvariant.charZero_sepClosure (hinv : IsLocalInvariant F K inv) : CharZero K := by
  have := hinv.charZero_base
  exact charZero_of_injective_algebraMap (algebraMap F K).injective

end Langlands.Endoscopy.Rigid
