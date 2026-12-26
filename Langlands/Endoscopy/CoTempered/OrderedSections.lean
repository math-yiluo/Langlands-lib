import Langlands.Endoscopy.Classification.LocalIntertwining
import Langlands.Representation.Aubert.General.GroupTransport

/-! # Reading the packet intertwiner in rational parabolic coordinates -/

noncomputable section
open CategoryTheory
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Aubert.General
universe g r

namespace OrderedSections
variable {G H L : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [Group L] [TopologicalSpace L] {P M U : Subgroup G}

/-- Coordinates on the two parabolics. The translating element can be
nontrivial when identifying the opposite parabolic. -/
structure Chart (A : ParabolicModel H L) (e : G ≃ₜ* H)
    (d : IsSemidirectDecomposition P M U) (hc : IsClosed (U : Set G)) (m : M ≃ₜ* L) where
  k : H
  parabolic : ∀ x : G, x ∈ P ↔ k * e x * k⁻¹ ∈ A.P
  projection : ∀ p : P, A.project ⟨k * e p * k⁻¹, (parabolic p).mp p.2⟩ = m (d.projection p)
  half : ∀ p : P, A.half.toMonoidHom ⟨k * e p * k⁻¹, (parabolic p).mp p.2⟩ =
    (inductionCharacter U P hc d.le_normalizer).toMonoidHom p

variable {A : ParabolicModel H L} {e : G ≃ₜ* H} {d : IsSemidirectDecomposition P M U}
    {hc : IsClosed (U : Set G)} {m : M ≃ₜ* L}

/-- The raw extension at the Levi, bundled on the smooth objects. -/
def extension (X : SmoothRep.{0,g,r} ℂ L) {w : A.Lift}
    (T : ParabolicModel.Operator X.representation w) :
    SmoothRep.pullback w.act.symm X ≅ X :=
  SmoothRep.mkIso T.extension

/-- A uniform identification of sections, including the normalized
operator followed by the actual extension. -/
structure Comparison (C : Chart A e d hc m) where
  b : ∀ X : SmoothRep.{0,g,r} ℂ L, Representation.Equiv
    ((A.ind X.representation).comp e.toMonoidHom)
    (((normalizedInductionFunctor d hc).obj (SmoothRep.pullback m X)).representation)
  eval : ∀ X f x, Induction.eval P (inducingRepresentation d hc (SmoothRep.pullback m X))
    (b X f) x = f.1.1 (C.k * e x)
  self : ∀ (X : SmoothRep.{0,g,r} ℂ L) {w : A.Lift} (T : ParabolicModel.Operator X.representation w) f,
    b X (T.selfMap f) =
      SmoothRep.hom ((SmoothRep.pullbackFunctor m ⋙ normalizedInductionFunctor d hc).map
        (extension X T).hom) (b (SmoothRep.pullback w.act.symm X) (T.normalized f))

end OrderedSections

/-- The group, projection and half-modulus equations give the model of
the whole induction and the image of its extension map. -/
def OrderedSectionsStatement : Prop :=
  ∀ {G H L : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [Group L] [TopologicalSpace L] {P M U : Subgroup G}
    {A : ParabolicModel H L} {e : G ≃ₜ* H} {d : IsSemidirectDecomposition P M U}
    {hc : IsClosed (U : Set G)} {m : M ≃ₜ* L} (C : OrderedSections.Chart A e d hc m),
    Nonempty (OrderedSections.Comparison.{g,r} C)

end Langlands.Endoscopy.CoTempered
