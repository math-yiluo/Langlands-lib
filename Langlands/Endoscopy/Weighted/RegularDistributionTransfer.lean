import Langlands.Endoscopy.Weighted.PairedTransfer
import Langlands.Endoscopy.Weighted.OrbitalGerm
import Langlands.Endoscopy.Weighted.WeightedForms
import Langlands.Endoscopy.Nonstandard.CorootOrbit
import Langlands.Endoscopy.Nonstandard.DualCenterCoefficient

/-! # The regular Lie distribution comparison in MW VII.9.2 -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard SimultaneousTransfer OrbitalGerm

universe u v w s

/-- Dual Levi center coordinates obtained from the actual common action and
the matching of the simple coroots. -/
def matchedCenter {A B : BasedDatum} {ψ : Isogeny A B}
    {Γ : Type w} [Group Γ] [Finite Γ] {ρ : CommonAction ψ Γ} {M : LeviPair ρ}
    {Ω : Type*} [Fintype Ω] (m : SimpleCorootMatching M Ω) : DualCenterData Γ A.simple Ω := by
  have stable (γ : Γ) (i : A.I) : i ∈ A.simple ↔ (ρ.first γ).indexEquiv i ∈ A.simple := by
    conv_rhs => rw [← (ρ.compat γ).1]
    exact ((ρ.first γ).indexEquiv.injective.mem_set_image).symm
  let act : Γ →* Equiv.Perm A.simple := {
    toFun := fun γ => (ρ.first γ).indexEquiv.subtypeEquiv (stable γ)
    map_one' := by
      ext i
      change (ρ.first 1).indexEquiv i = i.val
      rw [map_one]
      rfl
    map_mul' := by
      intro g h
      ext i
      change (ρ.first (g * h)).indexEquiv i =
        (ρ.first g).indexEquiv ((ρ.first h).indexEquiv i)
      rw [map_mul]
      rfl }
  refine ⟨act, m.orbit, m.onto, ?_, m.L, m.b, m.positive⟩
  intro i j
  rw [m.sameOrbit]
  exact exists_congr fun γ => (Subtype.ext_iff (a1 := act γ i) (a2 := j)).symm

/-- The nonstandard identity on regular Lie distributions in characteristic
zero, with the coefficient expressed by the kernel of the dual center map.
The forms and linear map are specified on orbital generators. -/
def RegularDistributionTransferStatement {A B : BasedDatum} {ψ : Isogeny A B}
    {Γ : Type w} [Group Γ] [Finite Γ] {ρ : CommonAction ψ Γ} (M : LeviPair ρ)
    {Ω : Type*} [Fintype Ω] (m : SimpleCorootMatching M Ω)
    {k : Type v} [Field k] [Finite k] {π₀ : Gal(AlgebraicClosure k/k) →* Γ}
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {L : Type s} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [CharZero L] {π : UnramifiedQuotient F Γ} {π' : UnramifiedQuotient L Γ}
    (P : LabelField π₀ π) (Q : LabelField π₀ π')
    (X : PairedLieEvaluation M π) (Y : PairedLieEvaluation M π')
    (D : Tests) (E : Tests) (i : RegularParameter π' ρ.first M.first → D.Index)
    (j : RegularParameter π' ρ.second M.second → E.Index)
    (J : Dist D →ₗ[ℂ] Dist E) (S : Unramified.Form D) (T : Unramified.Form E) : Prop :=
  Nonempty (matchedCenter m).Clearing ∧
  ∀ N : (matchedCenter m).Clearing, N.coefficient = ρ.coefficient M ∧
    (pairedPrimeBound ψ < ringChar k →
      PairedLieEvaluation.OrdinaryComparison P Q X Y → Y.Supported → X.IntegralIdentity →
      (∀ b, J (D.eval (i b)) = E.eval (j (Y.j b))) →
      (∀ b, S (D.eval (i b)) = Y.S b) → (∀ c, T (E.eval (j c)) = Y.T c) →
      ∀ U : Set (RegularParameter π' ρ.first M.first),
        (regularSpan D (i '' U)).map J = regularSpan E (j '' (Y.j '' U)) ∧
        ∀ δ ∈ regularSpan D (i '' U), S δ = (N.coefficient : ℂ) * T (J δ))

end Langlands.Endoscopy.Weighted
