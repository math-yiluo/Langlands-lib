import Langlands.AlgebraicGeometry.ComponentMonodromy
import Langlands.AlgebraicGeometry.SimultaneousNormalization

/-! # The marked component and its inertia in a simultaneous normalization -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v

namespace Langlands.AlgebraicGeometry

variable {S Z : Scheme.{u}} {G : Type v} [Group G] (p : Z ⟶ S)
  (ρ : G →* Aut (Over.mk p)) (b : S ⟶ Z) (hb : b ≫ p = 𝟙 S)
  {Ω : Type u} [Field Ω] (s : Spec (CommRingCat.of Ω) ⟶ S)

/-- Restrict an action over `S` to the fibre over a field-valued point. -/
def geometricFiberAction : G →* Aut (pullback p s) :=
  (((Over.pullback s) ⋙ Over.forget _).mapAut (Over.mk p)).comp ρ

/-- The fibre point selected by the section. -/
def geometricFiberMark : ↥(pullback p s) :=
  pullback.lift (s ≫ b) (𝟙 _) (by simp [Category.assoc, hb] : (s ≫ b) ≫ p = 𝟙 _ ≫ s)
    (IsLocalRing.closedPoint Ω)

/-- The inertia and stabilizer of the marked component of a fibre, in that order. -/
def fiberMonodromyPair : Subgroup G × Subgroup G :=
  let a := geometricFiberAction p ρ s
  let x := geometricFiberMark p b hb s
  (componentInertia a x, componentStabilizer a x)

/-- A connected family of simultaneous normalizations with a section has
constant marked inertia and stabilizer if every element fixing a geometric
point is killed by an integer invertible on the base. -/
def NormalizationMonodromyStatement : Prop :=
  ∀ {S Y Z : Scheme.{u}} [ConnectedSpace S] (y : Y ⟶ S) (ξ : Z ⟶ Y),
    IsReducedCurveFamily y → IsSimultaneousNormalization y ξ →
    ∀ {G : Type v} [Group G] (ρ : G →* Aut (Over.mk (ξ ≫ y)))
      (b : S ⟶ Z) (hb : b ≫ ξ ≫ y = 𝟙 S),
    (∀ g : G, HasGeometricFixedPointIn (ρ g).asIso.hom.left Set.univ →
      ∃ n : ℕ, 0 < n ∧ g ^ n = 1 ∧ IsUnit (n : Γ(S, ⊤))) →
    ∃ (U : Z.Opens) (I W : Subgroup G), IsClosed (U : Set Z) ∧
      ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (CommRingCat.of Ω) ⟶ S),
        pullback.fst (ξ ≫ y) s ⁻¹' (U : Set Z) =
          connectedComponent (geometricFiberMark (ξ ≫ y) b hb s) ∧
        fiberMonodromyPair (ξ ≫ y) ρ b hb s = (I, W)

end Langlands.AlgebraicGeometry
