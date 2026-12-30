import Langlands.Endoscopy.Cover.CoveredLGroup
import Langlands.Endoscopy.Cover.TorusSplitting

/-! # Twisting the ambient group of an L-embedding -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open CoveredLGroup

universe u v r s a b

section

variable {Γ M N : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M] [AddCommGroup N]
  {W : Type v} [Group W] [TopologicalSpace W]
  {D : Type r} {E : Type s} [Group D] [Group E] [TopologicalSpace D] [TopologicalSpace E]
  {G : Type a} {L : Type b} [Group G] [Group L] [TopologicalSpace G] [TopologicalSpace L]
  {τ : Representation ℤ Γ N} {ρ : Representation ℤ Γ M} {q : W →ₜ* Γ}
  {S : GroupExtension D E W} {R : GroupExtension G L W}
  (i : τ.IntertwiningMap ρ) (A : DualExtension τ q S) (B : DualExtension ρ q R)

/-- The product of the original factor with the ambient central factor
viewed in the centre of the smaller dual group. -/
def addCentralTwist (t : TwoCocycle τ) (z : TwoCocycle ρ) : TwoCocycle τ :=
  t * cocyclePull τ ρ i.toLinearMap i.isIntertwining z

/-- Simultaneous change of the original and ambient cocycles. -/
def productTransition (c : C(W, AnalyticDual τ)) (d : C(W, AnalyticDual ρ)) :
    C(W, AnalyticDual τ) :=
  c * ⟨fun w => analyticPull i (d w), (analyticPull i).continuous.comp d.continuous⟩

/-- The embedding covers the identity of the parameter group and agrees
with the inclusion of the ambient centre on the smaller dual side. -/
def RespectsAmbientCenter (t : TwoCocycle τ) (f : CoveredLGroup A t →ₜ* L) : Prop :=
  Topology.IsEmbedding f ∧ (∀ x, R.rightHom (f x) = projection A t x) ∧
    ∀ z, f (inl A t (A.center (analyticPull i z))) = κ B z

/-- Equality of the original and twisted maps on underlying spaces. -/
def SameLCoordinates (t : TwoCocycle τ) (z : TwoCocycle ρ) (f : CoveredLGroup A t →ₜ* L)
    (g : CoveredLGroup A (addCentralTwist i t z) →ₜ* CoveredLGroup B z) : Prop :=
  ∀ x, (g x).val = f ⟨x.val⟩

end

/-- The central twist in (3.2.1), with the transitions in both cochains. -/
def RetwistStatement : Prop :=
  ∀ {Γ M N : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M] [AddCommGroup N]
    {W : Type v} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    {D : Type r} {E : Type s} [Group D] [Group E] [TopologicalSpace D] [TopologicalSpace E]
    {G : Type a} {L : Type b} [Group G] [Group L] [TopologicalSpace G] [TopologicalSpace L]
    [IsTopologicalGroup E] [IsTopologicalGroup L]
    {τ : Representation ℤ Γ N} {ρ : Representation ℤ Γ M} {q : W →ₜ* Γ}
    {S : GroupExtension D E W} {R : GroupExtension G L W}
    (i : τ.IntertwiningMap ρ) (A : DualExtension τ q S) (B : DualExtension ρ q R)
    (t : TwoCocycle τ) (f : CoveredLGroup A t →ₜ* L), RespectsAmbientCenter i A B t f →
    ∀ z : TwoCocycle ρ,
      let p := addCentralTwist i t z
      (∃! g : CoveredLGroup A p →ₜ* CoveredLGroup B z, SameLCoordinates i A B t z f g) ∧
      ∀ g : CoveredLGroup A p →ₜ* CoveredLGroup B z, SameLCoordinates i A B t z f g →
        Topology.IsEmbedding g ∧ (∀ x, projection B z (g x) = projection A p x) ∧
        (∀ h, (g (inl A p h)).val = f (inl A t h)) ∧
        (∀ y : CoveredLGroup B z, y ∈ g.toMonoidHom.range ↔ y.val ∈ f.toMonoidHom.range) ∧
        ∀ (t' : TwoCocycle τ) (z' : TwoCocycle ρ) (c : C(W, AnalyticDual τ))
          (d : C(W, AnalyticDual ρ)), IsTransition q t t' c → IsTransition q z z' d →
          let p' := addCentralTwist i t' z'
          let k := productTransition i c d
          IsTransition q p p' k ∧
          ∀ (f' : CoveredLGroup A t' →ₜ* L) (g' : CoveredLGroup A p' →ₜ* CoveredLGroup B z'),
            RespectsAmbientCenter i A B t' f' → SameLCoordinates i A B t' z' f' g' →
            (∀ x : E, f' ⟨κ A (c (S.rightHom x)) * x⟩ = f ⟨x⟩) →
            ∃ (T : CoveredLGroup A p ≃ₜ* CoveredLGroup A p')
              (U : CoveredLGroup B z ≃ₜ* CoveredLGroup B z'),
              (∀ x, (T x).val = κ A (k (projection A p x)) * x.val) ∧
              (∀ y, (U y).val = κ B (d (projection B z y)) * y.val) ∧
              ∀ x, g' (T x) = U (g x)

end Langlands.Endoscopy.Cover
