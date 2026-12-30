import Langlands.Endoscopy.Cover.Levi.Factorization

/-! # Classical Weil embeddings obtained by twisting the covered embeddings -/

namespace Langlands.Endoscopy.Cover

open CoveredLGroup

universe u v r s a b

/-- The ordinary section formula of §6.2 and the comparison of the two triangles
in Proposition 6.3.1 and Lemma 6.4.3, given the cochain comparison. -/
def LeviClassicalStatement : Prop :=
  ∀ {Γ P : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup P]
    {W : Type v} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    {D : Type r} {E : Type s} [Group D] [Group E] [TopologicalSpace D] [TopologicalSpace E]
    [IsTopologicalGroup D] [IsTopologicalGroup E]
    {H : Type a} {G : Type b} [Group H] [Group G] [TopologicalSpace H] [TopologicalSpace G]
    [IsTopologicalGroup H] [IsTopologicalGroup G]
    {υ : Representation ℤ Γ P} {q : W →ₜ* Γ} {S : GroupExtension D E W}
    (A : DualExtension υ q S) (t : TwoCocycle υ)
    (T : GroupExtension H G W) (j : D →ₜ* H) (n : C(W, G))
    (η : CoveredLGroup A t →ₜ* G), IsLeviEmbedding A t T j n η →
    ∀ (r : W → D) (τ : E ≃ₜ* CoveredLGroup A t),
    (∀ x, (τ x).val = S.inl (r (S.rightHom x)) * x) →
    let ξ := η.comp (ContinuousMonoidHom.toContinuousMonoidHom τ)
    Function.Injective ξ ∧ (∀ x, T.rightHom (ξ x) = S.rightHom x) ∧
    (∀ d, ξ (S.inl d) = T.inl (j d)) ∧
    (∀ d w, ξ (S.inl d * A.splitting w) = T.inl (j (d * r w)) * n w) ∧
    ∀ {Y : Type u} [AddCommGroup Y] {ρ : Representation ℤ Γ Y}
      (u v : TwoCocycle ρ) (i : AnalyticDual ρ →* D)
      (U : weilPullback u q →ₜ* E) (V : weilPullback v q →ₜ* G)
      (α : weilPullback v q →ₜ* CoveredLGroup A t), IsTorusLeviEmbedding A t u v U α →
      (∀ z, U (weilPoint u q z 1) = S.inl (i z)) → (∀ y, η (α y) = V y) →
      ∀ (φ : ParameterLift u q) (ψ : ParameterLift v q) e f,
      ParameterTwist u q φ e → ParameterTwist v q ψ f →
      ∀ z : AnalyticDual ρ,
      (∀ w, r w * i (φ.val w).left = i (z * (ψ.val w).left * (q w • z)⁻¹)) →
      let ξ₁ := U.comp (ContinuousMonoidHom.toContinuousMonoidHom e)
      let ξ₂ := V.comp (ContinuousMonoidHom.toContinuousMonoidHom f)
      (∀ x, τ (ξ₁ x) = inl A t (i z) * α (f x) * (inl A t (i z))⁻¹) ∧
      (∀ x, ξ (ξ₁ x) = T.inl (j (i z)) * ξ₂ x * (T.inl (j (i z)))⁻¹) ∧
      ∀ (μ : E →ₜ* G) (ν : weilPullback (1 : TwoCocycle ρ) q →ₜ* E)
        (ω : weilPullback (1 : TwoCocycle ρ) q →ₜ* G) (g h : H) (m : D),
        (∀ x, μ x = T.inl g * ξ x * (T.inl g)⁻¹) →
        (∀ x, ν x = S.inl m * ξ₁ x * (S.inl m)⁻¹) →
        (∀ x, ω x = T.inl h * ξ₂ x * (T.inl h)⁻¹) →
        let a := T.inl (g * j m * j (i z) * h⁻¹)
        ∀ x, μ (ν x) = a * ω x * a⁻¹

end Langlands.Endoscopy.Cover
