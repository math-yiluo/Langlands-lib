import Langlands.Endoscopy.Weighted.PairedParameter

/-! # The nonstandard weighted identity on the full regular locus -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard

universe u w

variable {A B : BasedDatum} {ψ : Isogeny A B} {Γ : Type w} [Group Γ] [Finite Γ]
  {ρ : CommonAction ψ Γ} {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The equation on all rational regular parameters. The comparison on representatives
is specified separately by `MapsRegularParameters`. -/
def PairedRegularIdentity (M : LeviPair ρ) (π : UnramifiedQuotient F Γ)
    (j : RegularParameter π ρ.first M.first ≃ RegularParameter π ρ.second M.second)
    (S : RegularParameter π ρ.first M.first → ℂ) (T : RegularParameter π ρ.second M.second → ℂ) :
    Prop :=
  ∀ b, S b = (ρ.coefficient M : ℂ) * T (j b)

namespace PairedRegularIdentity

variable {M : LeviPair ρ} {π : UnramifiedQuotient F Γ}
  {j : RegularParameter π ρ.first M.first ≃ RegularParameter π ρ.second M.second}
  {S : RegularParameter π ρ.first M.first → ℂ} {T : RegularParameter π ρ.second M.second → ℂ}

/-- For functions supported on the integral locus it suffices to test integral
regular parameters, with no regularity condition on the reduction. -/
theorem iff_integral (hj : ∀ b, b.Integral ↔ (j b).Integral)
    (hS : ∀ b, ¬b.Integral → S b = 0) (hT : ∀ b, ¬b.Integral → T b = 0) :
    PairedRegularIdentity M π j S T ↔
      ∀ b : IntegralRegularParameter π ρ.first M.first,
        S b.val = (ρ.coefficient M : ℂ) * T (j b.val) := by
  refine ⟨fun h b => h b.val, fun h b => ?_⟩
  by_cases hb : b.Integral
  · exact h ⟨b, hb⟩
  · rw [hS b hb, hT (j b) (mt (hj b).mpr hb), mul_zero]

/-- Changing both centralizer normalizations by the same nonzero factor
at corresponding parameters leaves the identity unchanged. -/
theorem scale_iff (a : RegularParameter π ρ.first M.first → ℂ) (ha : ∀ b, a b ≠ 0) :
    PairedRegularIdentity M π j (fun b => a b * S b) (fun c => a (j.symm c) * T c) ↔
      PairedRegularIdentity M π j S T := by
  unfold PairedRegularIdentity
  apply forall_congr'
  intro b
  simp only [Equiv.symm_apply_apply]
  rw [mul_left_comm (ρ.coefficient M : ℂ), mul_right_inj' (ha b)]

end PairedRegularIdentity
end Langlands.Endoscopy.Weighted
