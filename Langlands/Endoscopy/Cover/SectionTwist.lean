import Langlands.Endoscopy.Cover.CoveredLGroup
import Langlands.BaseChange.TwistedCharacter.SemidirectTopology

/-! # Continuous realization of a covered L-group by a section -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open scoped SemidirectProduct
open CoveredLGroup

universe u v r s

section

variable {Γ M : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M]
  {W : Type v} [Group W] {H : Type r} [Group H] {E : Type s} [Group E]

/-- The ordinary L-group extension for a prescribed action on the dual group. -/
def splitDualRow (θ : W →* MulAut H) : GroupExtension H (H ⋊[θ] W) W where
  inl := SemidirectProduct.inl
  rightHom := SemidirectProduct.rightHom
  inl_injective := SemidirectProduct.inl_injective
  range_inl_eq_ker_rightHom := SemidirectProduct.range_inl_eq_ker_rightHom
  rightHom_surjective := SemidirectProduct.rightHom_surjective

variable [TopologicalSpace W] [TopologicalSpace H] [TopologicalSpace E]
  {υ : Representation ℤ Γ M} {q : W →ₜ* Γ} {θ : W →* MulAut H}

/-- The corrected section acts by the pinned action and has the prescribed
central factor set. -/
def HasSectionFactor (A : DualExtension υ q (splitDualRow θ)) (t : TwoCocycle υ)
    {S : GroupExtension H E W} (p : S.Section) : Prop :=
  Continuous p ∧ (∀ w, S.conjAct (p w) = θ w) ∧
  ∀ w v, p w * p v = S.inl (A.center (factor q t w v)) * p (w*v)

/-- The isomorphism in the section coordinates of (3.1.4). -/
def RealizesSection {A : DualExtension υ q (splitDualRow θ)} {t : TwoCocycle υ}
    {S : GroupExtension H E W} (p : S.Section) (e : CoveredLGroup A t ≃ₜ* E) : Prop :=
  ∀ x, e x = S.inl x.val.left * p x.val.right

end

/-- An action and an equivariant identification of the centre determine the
ordinary model. A section with the specified central factor identifies the
twist with the target extension compatibly with changes of section. -/
def SectionTwistStatement : Prop :=
  ∀ {Γ M : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M]
    {W : Type v} [Group W] [TopologicalSpace W] [IsTopologicalGroup W] [T1Space W]
    {H : Type r} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {υ : Representation ℤ Γ M} (q : W →ₜ* Γ) (θ : W →* MulAut H)
    (j : AnalyticDual υ →ₜ* H),
    Continuous (fun a : W × H => θ a.1 a.2) → Topology.IsEmbedding j →
    j.toMonoidHom.range = Subgroup.center H → (∀ w z, θ w (j z) = j (q w • z)) →
    IsTopologicalGroup (H ⋊[θ] W) ∧
    ∃ A : DualExtension υ q (splitDualRow θ), A.center = j ∧
      (∀ w, A.splitting w = SemidirectProduct.inr w) ∧ (∀ t, Law A t) ∧
      ∀ {E : Type s} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
        (S : GroupExtension H E W), Topology.IsEmbedding S.inl → Continuous S.rightHom →
        ∀ (t : TwoCocycle υ) (p : S.Section), HasSectionFactor A t p →
          (∃! e : CoveredLGroup A t ≃ₜ* E, RealizesSection p e) ∧
          ∀ e : CoveredLGroup A t ≃ₜ* E, RealizesSection p e →
            (∀ h, e (inl A t h) = S.inl h) ∧ (∀ w, e (lift A t w) = p w) ∧
            (∀ x, S.rightHom (e x) = projection A t x) ∧
            ∀ (t' : TwoCocycle υ) (p' : S.Section) (e' : CoveredLGroup A t' ≃ₜ* E),
              RealizesSection p' e' → ∀ c : C(W, AnalyticDual υ), IsTransition q t t' c →
                (∀ w, p w = S.inl (A.center (c w)) * p' w) →
                ∃! T : CoveredLGroup A t ≃ₜ* CoveredLGroup A t',
                  (∀ x, (T x).val = κ A (c (projection A t x)) * x.val) ∧
                  ∀ x, e' (T x) = e x

end Langlands.Endoscopy.Cover
