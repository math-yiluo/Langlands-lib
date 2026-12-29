import Langlands.Stabilization.Ordinary.Local.FullCompletion
import Langlands.Endoscopy.LocalDuality.ReductiveDuality

/-! # Cancellation of the inner twist obstruction at full places -/

open AlgebraicGeometry Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open Langlands.Endoscopy.LocalDuality Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.ClassFieldTheory.Global.FundamentalClass
open scoped NumberField.LiesOver Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Stabilization.Ordinary.Local

universe u v

noncomputable section

/-- The action on the dual centre's character module at a full place. -/
abbrev FullCompletion.localRep {F E : Type u} [Field F] [Field E] [NumberField F]
    [NumberField E] [Algebra F E] [IsGalois F E] (P : FullCompletion F E)
    {M : Type v} [AddCommGroup M] (ρ : Representation ℤ (E ≃ₐ[F] E) M) :=
  letI : P.w.1.asIdeal.LiesOver P.v.asIdeal := P.w.2
  ρ.comp (decompositionHom P.v P.w.1)

/-- The component comparison is induced by the identity on representatives. -/
def IsComponentComparison {Γ Δ M : Type*} [Group Γ] [Group Δ] [AddCommGroup M]
    (ρ : Representation ℤ Γ M) (τ : Representation ℤ Δ M)
    (e : Components ρ ≃* Components τ) : Prop :=
  fixedDual ρ = fixedDual τ ∧
    ∀ (κ : fixedDual ρ) (η : fixedDual τ), κ.val = η.val →
      e (component ρ κ) = component τ η

/-- Choose the multiplicity before choosing the splitting model. The first
`n` full places carry the transported character, with one further place
outside that set. The product on the global component group is trivial. -/
def FullTwistProductStatement : Prop :=
  ∀ (k Ω : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] [Field Ω] [Algebra k Ω] [IsSepClosure k Ω]
    (G : GroupScheme (Spec (CommRingCat.of k))) (hG : IsQuasiSplit G) (x : SchemeH1 k Ω G),
    let h := hG.isConnectedReductive
    let τ := fundamentalGroupGalois k G Ω h
    ∃ a : ReductiveClasses k Ω G h, HasReductiveInvariant k Ω G h x a ∧
      ∃ n : ℕ, 3 ≤ n ∧ orderOf a ∣ n ∧
      ∀ (F E : Type v) [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
        [IsGalois F E] (ρ : Representation ℤ (E ≃ₐ[F] E) (fundamentalGroup k G Ω h))
        (s : (Ω ≃ₐ[k] Ω) →* (E ≃ₐ[F] E)), Function.Surjective s → τ = ρ.comp s →
        ∀ Q : Fin (n + 1) → FullCompletion F E, Function.Injective (fun i => (Q i).v) →
          let R (i : Fin n) := (Q i.castSucc).localRep ρ
          Set.ncard (Set.range (fun i : Fin n => (Q i.castSucc).v)) = n ∧
          (Q (Fin.last n)).v ∉ Set.range (fun i : Fin n => (Q i.castSucc).v) ∧
          ∃ (e : Components ρ ≃* Components τ)
            (r : ∀ i : Fin n, Components ρ ≃* Components (R i)),
            IsComponentComparison ρ τ e ∧ (∀ i, IsComponentComparison ρ (R i) (r i)) ∧
            ∃! ψ : ∀ i : Fin n, Components (R i) →* ℂˣ,
              (∀ (i : Fin n) (κ : fixedDual τ),
                ψ i (r i (e.symm (component τ κ))) = torsionRestriction τ κ a) ∧
              ∀ c : Components ρ, ∏ i : Fin n, ψ i (r i c) = 1

end

end Langlands.Stabilization.Ordinary.Local
