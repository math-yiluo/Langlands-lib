import Langlands.Endoscopy.Cover.Levi.RepTwist

/-! # Transport of packets under the Weil-form isomorphisms -/

namespace Langlands.Endoscopy.Cover

open Refined CoveredLGroup

universe u v r s w p a b l

section
variable {W : Type v} {D : Type r} {E : Type s} {L : Type s} {J : Type w}
  [Group W] [Group D] [Group E] [Group L] [Group J]
  [TopologicalSpace W] [TopologicalSpace D] [TopologicalSpace E] [TopologicalSpace L]
  {j : D →* E} {j' : D →* L} {π : E →* W} {π' : L →* W}
  (P : Parameters.{p} J j π) (Q : Parameters.{p} J j' π') (τ : E ≃ₜ* L)

/-- The extra parameter tests on representatives in both directions. -/
def RespectsParameterTests : Prop :=
  (∀ x, let f := τ.toMonoidHom.comp (P.rep x)
        Q.algebraic (f.comp (MonoidHom.inr W J)) ∧ Q.jordan f) ∧
  (∀ x, let f := τ.symm.toMonoidHom.comp (Q.rep x)
        P.algebraic (f.comp (MonoidHom.inr W J)) ∧ P.jordan f)

/-- The change of representative on passing to the twisted parameter class. -/
def IsParameterTransport (e : P.Class ≃ Q.Class) : Prop :=
  ∀ x, ∃ d, ∀ y, Q.rep (e x) y = j' d * τ (P.rep x y) * (j' d)⁻¹

end

/-- The conditional packet comparison of Remark 6.4.5. -/
def LeviPacketsStatement : Prop :=
  ∀ {Γ N : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup N]
    {W : Type v} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    {D : Type r} {E : Type s} [Group D] [Group E] [TopologicalSpace D] [TopologicalSpace E]
    [IsTopologicalGroup D] [IsTopologicalGroup E]
    {υ : Representation ℤ Γ N} {q : W →ₜ* Γ} {S : GroupExtension D E W}
    (A : DualExtension υ q S) (t : TwoCocycle υ) {J : Type w} [Group J]
    (P : Parameters.{p} J S.inl S.rightHom)
    (Q : Parameters.{p} J (inl A t) (projection A t))
    {I : Type l} [Nonempty I] (τ : I → (E ≃ₜ* CoveredLGroup A t)),
    (∀ k d, τ k (S.inl d) = inl A t d) →
    (∀ k x, projection A t (τ k x) = S.rightHom x) →
    (∀ k, RespectsParameterTests P Q (τ k)) →
    (∀ k, ∃! e, IsParameterTransport P Q (τ k) e) ∧
    ∀ (e : I → (P.Class ≃ Q.Class)), (∀ k, IsParameterTransport P Q (τ k) (e k)) →
      ∀ {M : Type a} {X : Type b} [Group M] [Group X] [TopologicalSpace M] [TopologicalSpace X]
      (i : rootsOfUnity 2 ℂ →* X) (π : X →* M) (R : Spectrum.{p} M) (B : Spectrum.{p} X)
      (χ : I → GenuineCharacter i) (h : I → (R.Class ≃ {b : B.Class // Genuine i B b})),
      (∀ k a, IsClassTwist R B π (χ k).val.toMonoidHom a (h k a).val) →
      ∀ (matched : (W → AnalyticDual υ) → (M →ₜ* ℂˣ) → Prop),
      (∀ k l, ∃ c δ, matched c δ ∧
        (∀ x, τ k x = τ l (κ A (c (S.rightHom x)) * x)) ∧
        (∀ x, (χ k).val x = (χ l).val x * δ (π x))) →
      ∀ (packet : P.Class → Set R.Class), Function.Injective packet →
      (∀ x, (packet x).Nonempty) →
      (∀ c δ, matched c δ → ∀ x x',
        (∃ d, ∀ y, P.rep x' y = S.inl d * (κ A (c y.1) * P.rep x y) * (S.inl d)⁻¹) →
        ∀ a', a' ∈ packet x' ↔ ∃ a ∈ packet x,
          IsClassTwist R R (MonoidHom.id M) δ.toMonoidHom a a') →
      ∃! full : Q.Class → Set {b : B.Class // Genuine i B b},
        Function.Injective full ∧ (∀ x, (full x).Nonempty) ∧
        ∀ k x, full (e k x) = (h k) '' packet x

end Langlands.Endoscopy.Cover
