import Langlands.Endoscopy.Cover.CanonicalEmbedding
import Langlands.Endoscopy.Cover.CoveredLGroup
import Langlands.Endoscopy.Cover.TorusSplitting

/-! # Changing the kernel of a torus L-group along the connected centre -/

namespace Langlands.Endoscopy.Cover

open CoveredLGroup

universe u v r s w

/-- The extension pushout in Definition 6.4.1(2), with the action prescribed
by the splitting of the ordinary L-group. The map `f` goes from the algebraic
fundamental group to the cocharacters of the abelianization. -/
def LeviPushoutStatement : Prop :=
  ∀ {Γ P Y : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup P] [AddCommGroup Y]
    {W : Type v} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    {D : Type r} {E : Type s} [Group D] [Group E] [TopologicalSpace D] [TopologicalSpace E]
    [IsTopologicalGroup D] [IsTopologicalGroup E]
    {υ : Representation ℤ Γ P} {ρ : Representation ℤ Γ Y} {q : W →ₜ* Γ}
    {S : GroupExtension D E W} (A : DualExtension υ q S)
    (f : Representation.IntertwiningMap υ ρ) (_ : Function.Surjective f)
    (t : TwoCocycle ρ),
    let u := adjointCocycle f t
    let c := A.center.comp (analyticPull f)
    let i := CoveredLGroup.inl A u
    CoveredLGroup.Law A u ∧
    (∀ w v, A.center (factor q u w v) = c (factor q t w v)) ∧
    ∃ J : weilPullback t q →ₜ* CoveredLGroup A u,
      Function.Injective J ∧
      (∀ z w, J (weilPoint t q z w) = i (c z) * lift A u w) ∧
      (∀ y, projection A u (J y) = y.val.2) ∧
      (∀ (y : weilPullback t q) d d', A.splitting y.val.2 * S.inl d = S.inl d' * A.splitting y.val.2 →
        J y * i d = i d' * J y) ∧
      ∀ (X : Type w) [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
        (a : D →ₜ* X) (b : weilPullback t q →ₜ* X),
        (∀ z, b (weilPoint t q z 1) = a (c z)) →
        (∀ (y : weilPullback t q) d d', A.splitting y.val.2 * S.inl d = S.inl d' * A.splitting y.val.2 →
          b y * a d = a d' * b y) →
        ∃! h : CoveredLGroup A u →ₜ* X, (∀ d, h (i d) = a d) ∧ ∀ y, h (J y) = b y

end Langlands.Endoscopy.Cover
