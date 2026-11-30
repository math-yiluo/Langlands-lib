import Langlands.Correspondence.Laumon.BoundaryStalkInvariants

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry.ProEtale Pointwise

namespace Langlands.Henniart.Laumon

attribute [local instance] Ideal.Quotient.field

variable {C : Scheme.{u}} [IsIntegral C] (U : C.Opens) [Nonempty U]
  {W : C.Opens} [Nonempty W] (hW : IsAffineOpen W) [IsDedekindDomain Γ(C, W)]
  {ℓ : ℕ} [Fact ℓ.Prime] (F : ProEtale.LisseSheaf ℓ U) (z : C.finitePoints) (hzW : z.1 ∈ W)

local notation "Ω₀" => SeparableClosure C.functionField
set_option quotPrecheck false in
local notation "B" => integralClosure Γ(C, W) Ω₀
set_option quotPrecheck false in
local notation "p" => (hW.primeIdealOf ⟨z.1, hzW⟩).asIdeal

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- Specialization at all places above a point gives the family of invariant images, with
transport along the residue fields of conjugate places. -/
theorem exists_boundaryStalkRestriction_family (hp0 : p ≠ ⊥) :
    ∃ f : ∀ (Q : Ideal B) [Q.IsMaximal], Q.under Γ(C, W) = p →
        (placeDirectImageStalk C U ℓ W hW Q F →ₗ[PadicAlgCl ℓ] genericMonodromy C U ℓ F),
      (∀ (Q : Ideal B) [Q.IsMaximal] (hQ : Q.under Γ(C, W) = p),
        Function.Injective (f Q hQ) ∧
        ∀ v, v ∈ LinearMap.range (f Q hQ) ↔
          ∀ σ ∈ Q.inertia Gal(Ω₀/C.functionField),
            (genericMonodromy C U ℓ F).representation σ v = v) ∧
      ∀ (Q Q' : Ideal B) [Q.IsMaximal] [Q'.IsMaximal]
        (hQ : Q.under Γ(C, W) = p) (hQ' : Q'.under Γ(C, W) = p)
        (τ : Gal(Ω₀/C.functionField))
        (τ' : AlgebraicClosure (B ⧸ Q) ≃ₐ[Γ(C, W)] AlgebraicClosure (B ⧸ Q')),
        Q' = τ • Q →
        (∀ b : B, τ' (algebraMap _ _ (Ideal.Quotient.mk Q b)) =
          algebraMap _ _ (Ideal.Quotient.mk Q' (τ • b))) →
        ∀ v, f Q' hQ' (placeStalkTransport C U ℓ W hW Q Q' F τ' v) =
          (genericMonodromy C U ℓ F).representation τ (f Q hQ v) := by
  have hp : (p).IsMaximal := hW.isMaximal_primeIdealOf z hzW
  have hwe (Q : Ideal B) [Q.IsMaximal] (hQ : Q.under Γ(C, W) = p) :
      WeaklyEtale (specInertiaInvariantsTo hW Q) := by
    have : Q.LiesOver p := ⟨hQ.symm⟩
    exact weaklyEtale_specInertiaInvariantsTo hW Q z hzW
  let f (Q : Ideal B) [Q.IsMaximal] (hQ : Q.under Γ(C, W) = p) :=
    letI := hwe Q hQ
    boundaryStalkRestriction U hW F Q
  refine ⟨f, ?_, ?_⟩
  · intro Q _ hQ
    have : Q.LiesOver p := ⟨hQ.symm⟩
    have := hwe Q hQ
    exact boundaryStalkRestriction_injective_and_range U hW F Q z.1 hzW hp0
  · intro Q Q' _ _ hQ hQ' τ τ' hτ hτ' v
    have := hwe Q hQ
    have := hwe Q' hQ'
    exact boundaryStalkRestriction_conjugate U hW F Q Q' τ hτ τ' hτ' v

end Langlands.Henniart.Laumon
