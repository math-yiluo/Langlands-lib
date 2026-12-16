import Langlands.AlgebraicGeometry.ComponentMonodromy
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import StacksFrontier.AlgebraicGeometry.Properties.Normal

/-! # Detecting inertia by pointed finite étale covers -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v

namespace Langlands.AlgebraicGeometry

/-- The two points lift with the specified common second coordinate to the
same connected component of the pullback. -/
def SameComponentOver {k : Type u} [Field k] {C X E : Scheme.{u}}
    (π : C ⟶ X) (f : E ⟶ X) (c d : Spec (CommRingCat.of k) ⟶ C)
    (e : Spec (CommRingCat.of k) ⟶ E) : Prop :=
  ∃ a b : Spec (CommRingCat.of k) ⟶ pullback π f,
    a ≫ pullback.fst π f = c ∧ b ≫ pullback.fst π f = d ∧
    a ≫ pullback.snd π f = e ∧ b ≫ pullback.snd π f = e ∧
    b (IsLocalRing.closedPoint k) ∈ connectedComponent (a (IsLocalRing.closedPoint k))

/-- The set of elements preserving the component through `(c,e)` after
pullback to a pointed cover of `X`. -/
def markedPullbackTest {k : Type u} [Field k] {C X E : Scheme.{u}}
    {G : Type v} [Group G] (ρ : G →* Aut C) (π : C ⟶ X)
    (c : Spec (CommRingCat.of k) ⟶ C) (f : E ⟶ X) (e : Spec (CommRingCat.of k) ⟶ E) :
    Set G :=
  {g | SameComponentOver π f c (c ≫ (ρ g).asIso.hom) e}

/-- For a normal cover which is a torsor over a dense open containing
the mark, every pointed finite étale test contains the inertia and is
contained in the component stabilizer. Some such test realizes inertia. -/
def EtaleInertiaTestStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (X C : Scheme.{u})
    (x : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 x] [ConnectedSpace X]
    (π : C ⟶ X) [IsFinite π] [IsNormal C] (G : Type v) [Group G] [Finite G]
    (ρ : G →* Aut C), (∀ g : G, (ρ g).asIso.hom ≫ π = π) →
    ∀ (U : X.Opens) [Etale (π ∣_ U)], Dense (π ⁻¹' (U : Set X)) →
    (∀ (K : Type u) [Field K] [IsAlgClosed K] (a b : Spec (CommRingCat.of K) ⟶ C),
      a ≫ π = b ≫ π → Set.range (a ≫ π) ⊆ (U : Set X) →
        ∃! g : G, b = a ≫ (ρ g).asIso.hom) →
    ∀ c : Spec (CommRingCat.of k) ⟶ C, Set.range (c ≫ π) ⊆ (U : Set X) →
      let z := c (IsLocalRing.closedPoint k)
      let I := componentInertia ρ z
      let W := componentStabilizer ρ z
      (∀ (E : Scheme.{u}) (f : E ⟶ X) [IsFinite f] [Etale f]
        (e : Spec (CommRingCat.of k) ⟶ E), e ≫ f = c ≫ π →
        (I : Set G) ⊆ markedPullbackTest ρ π c f e ∧
        markedPullbackTest ρ π c f e ⊆ (W : Set G)) ∧
      ∃ (E : Scheme.{u}) (f : E ⟶ X) (e : Spec (CommRingCat.of k) ⟶ E),
        IsFinite f ∧ Etale f ∧ e ≫ f = c ≫ π ∧ markedPullbackTest ρ π c f e = (I : Set G)

end Langlands.AlgebraicGeometry
