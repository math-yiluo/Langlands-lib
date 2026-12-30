import Langlands.Endoscopy.Cover.CanonicalEmbedding
import Langlands.Endoscopy.Cover.Levi.Embedding

/-! # The full torus L-group inside the covered Levi -/

namespace Langlands.Endoscopy.Cover

open CoveredLGroup

universe u v r s a b

section
variable {Γ P Y : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup P] [AddCommGroup Y]
  {W : Type v} [Group W] [TopologicalSpace W]
  {D : Type r} {E : Type s} [Group D] [Group E] [TopologicalSpace D] [TopologicalSpace E]
  {υ : Representation ℤ Γ P} {ρ : Representation ℤ Γ Y} {q : W →ₜ* Γ}
  {S : GroupExtension D E W}

/-- The map from the *full* torus twist `v` uses the torus-to-Levi formula
for `u` in the underlying space of the twist by `t`. -/
def IsTorusLeviEmbedding (A : DualExtension υ q S) (t : TwoCocycle υ)
    (u v : TwoCocycle ρ) (U : weilPullback u q →ₜ* E)
    (α : weilPullback v q →ₜ* CoveredLGroup A t) : Prop :=
  Function.Injective α ∧ (∀ y, projection A t (α y) = y.val.2) ∧
  ∀ z w, (α (weilPoint v q z w)).val = U (weilPoint u q z w)

end

/-- Aligned pinned formulas give a factorization and the factor identity.
The last clause compares the maps after simultaneous changes of choices. -/
def LeviFactorizationStatement : Prop :=
  ∀ {Γ P Y : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup P] [AddCommGroup Y]
    {W : Type v} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    {D : Type r} {E : Type s} [Group D] [Group E] [TopologicalSpace D] [TopologicalSpace E]
    [IsTopologicalGroup D] [IsTopologicalGroup E]
    {H : Type a} {G : Type b} [Group H] [Group G] [TopologicalSpace H] [TopologicalSpace G]
    [IsTopologicalGroup H] [IsTopologicalGroup G]
    {υ : Representation ℤ Γ P} {ρ : Representation ℤ Γ Y} {q : W →ₜ* Γ}
    {S : GroupExtension D E W} (A : DualExtension υ q S) (t : TwoCocycle υ)
    (T : GroupExtension H G W) (j : D →ₜ* H) (n : C(W, G))
    (η : CoveredLGroup A t →ₜ* G), IsLeviEmbedding A t T j n η →
    ∀ (u v : TwoCocycle ρ) (i : AnalyticDual ρ →* D) (k : W → D), k 1 = 1 →
    ∀ (U : weilPullback u q →ₜ* E) (V : weilPullback v q →ₜ* G), Function.Injective V →
    (∀ z w, U (weilPoint u q z w) = S.inl (i z * k w) * A.splitting w) →
    (∀ z w, V (weilPoint v q z w) = T.inl (j (i z * k w)) * n w) →
    (∀ w x, i (factor q v w x) = A.center (factor q t w x) * i (factor q u w x)) ∧
    (∃! α, IsTorusLeviEmbedding A t u v U α) ∧
    ∀ α, IsTorusLeviEmbedding A t u v U α →
      (∀ z, α (weilPoint v q z 1) = inl A t (i z)) ∧
      (∀ y, η (α y) = V y) ∧
      ∀ (t' : TwoCocycle υ) (u' v' : TwoCocycle ρ) (U' : weilPullback u' q →ₜ* E)
        (α' : weilPullback v' q →ₜ* CoveredLGroup A t')
        (η' : CoveredLGroup A t' →ₜ* G)
        (e : CoveredLGroup A t ≃ₜ* CoveredLGroup A t')
        (c : W → AnalyticDual υ) (p r : W → AnalyticDual ρ) (m : D) (g : H),
        IsTorusLeviEmbedding A t' u' v' U' α' →
        (∀ y, (e y).val = κ A (c (projection A t y)) * y.val) →
        (∀ w, i (r w) = A.center (c w) * i (p w)) →
        (∀ z w, U' (weilPoint u' q (z * p w) w) =
          S.inl m * U (weilPoint u q z w) * (S.inl m)⁻¹) →
        (∀ y, η' (e y) = T.inl g * η y * (T.inl g)⁻¹) →
        ∀ z w, let d := inl A t' m
               let h := T.inl (g * j m)
               α' (weilPoint v' q (z * r w) w) = d * e (α (weilPoint v q z w)) * d⁻¹ ∧
               η' (α' (weilPoint v' q (z * r w) w)) = h * V (weilPoint v q z w) * h⁻¹

end Langlands.Endoscopy.Cover
