import Langlands.Endoscopy.Cover.CoveredLGroup

/-! # Subgroups of central twists containing the dual centre -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open CoveredLGroup

universe u v r s

section

variable {Γ M : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M]
  {W : Type v} [Group W] [TopologicalSpace W]
  {D : Type r} {E : Type s} [Group D] [Group E] [TopologicalSpace D] [TopologicalSpace E]
  {ρ : Representation ℤ Γ M} {q : W →ₜ* Γ} {S : GroupExtension D E W}
  (A : DualExtension ρ q S) (t : TwoCocycle ρ)

/-- Subgroups containing the centre of the dual group in the ordinary extension. -/
abbrev OverDualCenter := {P : Subgroup E // ∀ z, κ A z ∈ P}

/-- Subgroups containing the same centre in the twisted extension. -/
abbrev OverTwistedCenter :=
  {R : Subgroup (CoveredLGroup A t) // ∀ z, inl A t (A.center z) ∈ R}

end

/-- The subgroup correspondence of §3.2, with its behaviour on projections,
dual groups, conjugation by the dual group and changes of cocycle. -/
def TwistSubgroupStatement : Prop :=
  ∀ {Γ M : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M]
    {W : Type v} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    {D : Type r} {E : Type s} [Group D] [Group E] [TopologicalSpace D] [TopologicalSpace E]
    [IsTopologicalGroup E] {ρ : Representation ℤ Γ M} {q : W →ₜ* Γ} {S : GroupExtension D E W}
    (A : DualExtension ρ q S) (t : TwoCocycle ρ),
    ∃! e : OverDualCenter A ≃o OverTwistedCenter A t,
      (∀ P (x : CoveredLGroup A t), x ∈ (e P).val ↔ x.val ∈ P.val) ∧
      (∀ P, projection A t '' ((e P).val : Set (CoveredLGroup A t)) = S.rightHom '' (P.val : Set E) ∧
        (∀ d, inl A t d ∈ (e P).val ↔ S.inl d ∈ P.val) ∧
        ∀ d x, inl A t d * x * (inl A t d)⁻¹ ∈ (e P).val ↔
          S.inl d * x.val * (S.inl d)⁻¹ ∈ P.val) ∧
      ∀ (u : TwoCocycle ρ) (c : C(W, AnalyticDual ρ)), IsTransition q t u c →
        ∃! a : CoveredLGroup A t ≃ₜ* CoveredLGroup A u,
          (∀ x, (a x).val = κ A (c (projection A t x)) * x.val) ∧
          ∀ (P : OverDualCenter A) x, (a x).val ∈ P.val ↔ x ∈ (e P).val

end Langlands.Endoscopy.Cover
