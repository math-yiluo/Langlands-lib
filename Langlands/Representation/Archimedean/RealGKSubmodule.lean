import Langlands.Representation.Archimedean.GKModuleQuotient
import Langlands.Representation.Archimedean.BGChaseReps
import Langlands.Representation.Archimedean.RealLargeLanglandsQuotientReduction

/-! # Real Harish-Chandra submodules -/

noncomputable section

open scoped Matrix TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

section Compact

variable {K V W : Type*} [Group K] [TopologicalSpace K]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ K V} {σ : Representation ℂ K W}

/-- Compact admissibility descends along an injective compact intertwiner. -/
theorem IsAdmissibleGKModule.of_injective (hσ : IsAdmissibleGKModule σ)
    (A : ρ.IntertwiningMap σ) (hA : Function.Injective A) : IsAdmissibleGKModule ρ := by
  intro d τ hτ
  have : Module.Finite ℂ (gkIntertwiners σ d τ) := hσ d τ hτ
  let Φ : gkIntertwiners ρ d τ →ₗ[ℂ] gkIntertwiners σ d τ :=
    { toFun := fun T => ⟨A.toLinearMap ∘ₗ T.val, fun k x => by
        simp only [LinearMap.comp_apply, T.2 k x, Representation.IntertwiningMap.toLinearMap_apply,
          A.isIntertwining]⟩
      map_add' := fun T U => Subtype.ext (LinearMap.comp_add _ _ _)
      map_smul' := fun c T => Subtype.ext (LinearMap.comp_smul _ _ _) }
  refine Module.Finite.of_injective Φ fun x y hxy => ?_
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  exact hA (LinearMap.congr_fun (congrArg Subtype.val hxy) v)

end Compact

section Real

variable {n : ℕ} {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

local notation "K" => Matrix.unitaryGroup (Fin n) ℝ
local notation "L" => ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℝ

/-- The real Harish-Chandra module axioms descend along an injective
compact and Lie intertwiner. -/
theorem IsRealGKModule.of_injective
    {ρ : Representation ℂ K V} {π : L →ₗ⁅ℂ⁆ Module.End ℂ V}
    {σ : Representation ℂ K W} {ψ : L →ₗ⁅ℂ⁆ Module.End ℂ W}
    (h : IsRealGKModule n σ ψ) (A : ρ.IntertwiningMap σ) (hA : Function.Injective A)
    (hL : ∀ X v, A (π (1 ⊗ₜ X) v) = ψ (1 ⊗ₜ X) (A v)) : IsRealGKModule n ρ π := by
  obtain ⟨Q, hQ⟩ := A.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hA)
  have hQa (x : V) : Q (A x) = x := LinearMap.congr_fun hQ x
  have hc (k : K) (x : V) : Q (σ k (A x)) = ρ k x := by rw [← A.isIntertwining, hQa]
  have hq (X : Matrix (Fin n) (Fin n) ℝ) (x : V) : Q (ψ (1 ⊗ₜ X) (A x)) = π (1 ⊗ₜ X) x := by
    rw [← hL, hQa]
  refine ⟨fun x => (FiniteVectors.isFiniteVector_map_iff A hA x).mp (h.1 (A x)), ?_, ?_, ?_⟩
  · intro x ℓ
    simpa only [LinearMap.comp_apply, hc] using h.2.1 (A x) (ℓ.comp Q)
  · intro γ X hγ hX x ℓ
    simpa only [LinearMap.comp_apply, hc, hq] using h.2.2.1 γ X hγ hX (A x) (ℓ.comp Q)
  · intro k X x
    apply hA
    simp only [A.isIntertwining, hL]
    exact h.2.2.2 k X (A x)

variable {ρ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℝ) V}
  {π : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℝ) →ₗ⁅ℂ⁆ Module.End ℂ V}

/-- A stable submodule with its restricted compact and complex Lie actions is
an admissible real Harish-Chandra module. -/
def RealGKSubmoduleStatement : Prop :=
  IsRealGKModule n ρ π → IsAdmissibleGKModule ρ →
    ∀ (U : Submodule ℂ V) (hU : IsGKSubmodule ρ π U),
      let CU : Subrepresentation ρ := ⟨U, hU.1⟩
      let LU := BGChase.restrictLie π U hU.2
      IsRealGKModule n CU.toRepresentation LU ∧ IsAdmissibleGKModule CU.toRepresentation

theorem realGKSubmodule : RealGKSubmoduleStatement (n := n) (ρ := ρ) (π := π) := by
  intro hρ ha U hU CU LU
  let A : CU.toRepresentation.IntertwiningMap ρ :=
    U.subtype.intertwiningMap_of_isIntertwiningMap _ _ (fun _ _ => rfl)
  exact ⟨hρ.of_injective A Subtype.val_injective (fun _ _ => rfl), ha.of_injective A Subtype.val_injective⟩

end Real
end Langlands.Archimedean
