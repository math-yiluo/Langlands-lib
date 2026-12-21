import Langlands.Stabilization.Geometric.OrbitalDomains
import Langlands.Stabilization.Geometric.GeometricExpansion

/-! # Support on the induced geometric domains -/

noncomputable section

open Langlands.Global
open scoped Classical

universe u v w r

namespace Langlands.Stabilization.Geometric

open GeometricRange

namespace OrbitalLevis

variable {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    (L : OrbitalLevis A) (p : A.ζ.Part A.V)

/-- Project ordinary induced classes onto one stable semisimple part. -/
def ordinaryGenerators : Set (A.D.U p) :=
  {x | (∃ γ, (⟨p, γ⟩ : A.D.Γ) ∈ A.D.Γell ∧ x = A.D.A p γ) ∨
    ∃ i, ∃ μ ∈ (L.levi i).M.D.Γell, x = (L.levi i).indΓ μ p}

/-- The analogous projected generators before stable restriction. -/
def extendedGenerators : Set (A.D.U p) :=
  {x | (∃ δ, (⟨p, δ⟩ : A.D.ΔE) ∈ A.C.ΔEell ∧ x = A.D.B p δ) ∨
    ∃ i, ∃ ν ∈ (L.levi i).M.C.ΔEell, x = (L.levi i).indΔ ν p}

/-- The span condition on the invariant expansion (2.8). -/
def InvariantGenerated : Prop :=
  ∀ q, A.C.invariantBlocks orbital q ∈ Submodule.span ℂ (L.ordinaryGenerators q)

/-- The corresponding condition on the proper sum alone. -/
def ProperGenerated : Prop :=
  ∀ q, A.C.properSum orbital q ∈ Submodule.span ℂ (L.extendedGenerators q)

/-- The statement on the residual preserved in the auxiliary recursion. -/
def ResidualGenerated : Prop :=
  ∀ q, CoefficientFibre.residual (A.D.A q) (A.C.invariant orbital q)
    (A.C.properSum orbital q) ∈ Submodule.span ℂ (L.extendedGenerators q)

end OrbitalLevis

/-- Inverse transfer for induction, support of the recursive coefficients
and Lemma 7.2 on the orbital domains. -/
def OrbitalSupportStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    (L : OrbitalLevis A),
    (∀ i (μ : (L.levi i).M.D.Γ) p, (L.levi i).indΓ μ p =
      ∑ ν ∈ ((L.levi i).M.D.inverse μ).support,
        (L.levi i).M.D.inverse μ ν • (L.levi i).indΔ ν p) ∧
    L.Γ ⊆ L.ΓE ∧
    ((∀ i, (L.levi i).RestrictionLaws) → L.Δ = L.ΔE ∩ A.D.Δ) ∧
    (∀ p, Submodule.span ℂ (L.ordinaryGenerators p) ≤
      Submodule.span ℂ (L.extendedGenerators p)) ∧
    (L.InvariantGenerated → L.ProperGenerated →
      L.ResidualGenerated ∧ (∀ γ, A.C.a γ ≠ 0 → γ ∈ L.Γ) ∧
      A.C.Covers orbital L.ΓE L.ΔE ∧
      (A.C.FormSupport orbital →
        (∀ f, A.C.invariantForm orbital f = ∑ᶠ γ ∈ L.ΓE, A.C.invariantTerm orbital f γ) ∧
        (∀ f, A.C.endoscopicForm orbital f = ∑ᶠ γ ∈ L.ΓE, A.C.endoscopicTerm orbital f γ) ∧
        (∀ h f, A.C.residualForm orbital h f = ∑ᶠ δ ∈ L.ΔE, A.C.residualTerm orbital f δ) ∧
        ((∀ i, (L.levi i).RestrictionLaws) → L.OrbitalComparison →
          A.C.FormsAgree orbital ∧ ∀ h, A.C.ResidualStable orbital h) ∧
        ((∀ i, (L.levi i).RestrictionLaws) → A.ζ.WeylConstant A.V →
          A.D.LocalVariation orbital → A.D.StableSpan →
          A.C.FormsAgree orbital → (∀ h, A.C.ResidualStable orbital h) →
          L.OrbitalComparison)))

end Langlands.Stabilization.Geometric
