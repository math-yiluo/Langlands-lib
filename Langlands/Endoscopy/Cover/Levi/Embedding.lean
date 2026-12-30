import Langlands.Endoscopy.Cover.CoveredLGroup

/-! # Extending the inclusion of the dual Levi by a pinned section -/

namespace Langlands.Endoscopy.Cover

open CoveredLGroup

universe u v r s a b

section
variable {Γ P : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup P]
  {W : Type v} [Group W] [TopologicalSpace W]
  {D : Type r} {E : Type s} [Group D] [Group E] [TopologicalSpace D] [TopologicalSpace E]
  {H : Type a} {G : Type b} [Group H] [Group G] [TopologicalSpace H] [TopologicalSpace G]
  {υ : Representation ℤ Γ P} {q : W →ₜ* Γ} {S : GroupExtension D E W}
  (A : DualExtension υ q S) (t : TwoCocycle υ)
  (T : GroupExtension H G W) (j : D →ₜ* H) (n : C(W, G))

/-- Pinned identities for the section `n(w) = n(σ_M,G) ⋊ w` of the ambient extension.
The action on the dual Levi is read from its ordinary pinned splitting. -/
def IsLeviSection : Prop :=
  Function.Injective j ∧ (∀ w, T.rightHom (n w) = w) ∧
  (∀ w d d', A.splitting w * S.inl d = S.inl d' * A.splitting w →
    n w * T.inl (j d) = T.inl (j d') * n w) ∧
  ∀ w v, n w * n v = T.inl (j (A.center (factor q t w v))) * n (w * v)

/-- The first formula of the proof of Kaletha, Lemma 6.4.3. -/
def IsLeviEmbedding (η : CoveredLGroup A t →ₜ* G) : Prop :=
  Function.Injective η ∧ (∀ x, T.rightHom (η x) = projection A t x) ∧
  (∀ d, η (inl A t d) = T.inl (j d)) ∧
  ∀ d w, η (inl A t d * lift A t w) = T.inl (j d) * n w

end

/-- The covered Levi embedding, including the change of gauge and of pinning
on the section and the induced conjugation on the whole group. -/
def LeviEmbeddingStatement : Prop :=
  ∀ {Γ P : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup P]
    {W : Type v} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    {D : Type r} {E : Type s} [Group D] [Group E] [TopologicalSpace D] [TopologicalSpace E]
    [IsTopologicalGroup D] [IsTopologicalGroup E]
    {H : Type a} {G : Type b} [Group H] [Group G] [TopologicalSpace H] [TopologicalSpace G]
    [IsTopologicalGroup H] [IsTopologicalGroup G]
    {υ : Representation ℤ Γ P} {q : W →ₜ* Γ} {S : GroupExtension D E W}
    (A : DualExtension υ q S) (t : TwoCocycle υ)
    (T : GroupExtension H G W) (_ : TopologicalGroup.IsSES T.inl T.rightHom)
    (j : D →ₜ* H) (n : C(W, G)), IsLeviSection A t T j n →
    (∃! η, IsLeviEmbedding A t T j n η) ∧
    ∀ (u : TwoCocycle υ) (c : C(W, AnalyticDual υ)), IsTransition q t u c →
      ∃ e : CoveredLGroup A t ≃ₜ* CoveredLGroup A u,
        (∀ x, (e x).val = κ A (c (projection A t x)) * x.val) ∧
        ∀ (j' : D →ₜ* H) (n' : C(W, G)) (g : H),
          (∀ d, j' d = g * j d * g⁻¹) →
          (∀ w, T.inl (j' (A.center (c w))) * n' w = T.inl g * n w * (T.inl g)⁻¹) →
          IsLeviSection A u T j' n' ∧
          ∀ η η', IsLeviEmbedding A t T j n η → IsLeviEmbedding A u T j' n' η' →
            ∀ x, η' (e x) = T.inl g * η x * (T.inl g)⁻¹

end Langlands.Endoscopy.Cover
