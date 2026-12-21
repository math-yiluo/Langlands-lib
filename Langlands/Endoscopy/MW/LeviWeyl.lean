import Langlands.Endoscopy.MW.Parabolic
import Langlands.GroupScheme.Rational.ParabolicPointConjugation

/-! # Rational Weyl transporters of Levi spaces -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj Pointwise

universe u

namespace Langlands.Endoscopy.MW

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- Left conjugation in the component of `θ`. -/
def twistedConjugate (θ : G ≅ G) (g : rationalPoints G)
    {T : Over (Spec (CommRingCat.of F))} (x : T ⟶ G.X) : T ⟶ G.X :=
  G.constantPoint g T * x * (G.constantPoint g T ≫ θ.hom.hom.hom)⁻¹

namespace LeviSpace

variable {θ : G ≅ G} (A B : LeviSpace θ)

/-- Conjugacy of the embedded spaces on all test schemes by a rational element. -/
def Transports (g : rationalPoints G) : Prop :=
  ∀ (T : Over (Spec (CommRingCat.of F))) (x : T ⟶ G.X),
    twistedConjugate θ g x ∈ B.leviPoints θ T ↔ x ∈ A.leviPoints θ T

/-- The ordinary Levi in `G(F)`. -/
abbrev points : Subgroup (rationalPoints G) := (SubgroupFunctor.range A.m).rationalPoints

/-- Representatives with right multiplication by the source Levi. -/
def coset (g : rationalPoints G) : Set (rationalPoints G) := {h | g⁻¹ * h ∈ A.points}

/-- `W(A,B)` as the set of cosets of transporters. -/
def weyl : Set (Set (rationalPoints G)) :=
  {s | ∃ g, A.Transports B g ∧ s = A.coset g}

end LeviSpace

/-- Conjugation on a single origin together with transport of ordinary Levis
detects transport of the spaces. The resulting finite Weyl sets compose by
set multiplication, with the source on the right. -/
def LeviWeylStatement : Prop :=
  ∀ {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {θ : G ≅ G} (A B : LeviSpace θ),
    (∀ g : rationalPoints G, A.Transports B g ↔
      SubgroupFunctor.range (A.m ≫ (G.innerIso g).hom) = SubgroupFunctor.range B.m ∧
      twistedConjugate θ g A.origin.z ∈ B.leviPoints θ (Over.mk (𝟙 _))) ∧
    (∀ g h : rationalPoints G, A.coset g = A.coset h ↔ g⁻¹ * h ∈ A.points) ∧
    (∀ g : rationalPoints G, A.coset g ∈ A.weyl B ↔ A.Transports B g) ∧
    (A.weyl B).Finite ∧
    (↑A.points : Set (rationalPoints G)) ∈ A.weyl A ∧
    (∀ g : rationalPoints G, A.Transports B g →
      B.Transports A g⁻¹ ∧ (A.coset g)⁻¹ = B.coset g⁻¹ ∧
      (A.coset g)⁻¹ * A.coset g = ↑A.points ∧ A.coset g * (A.coset g)⁻¹ = ↑B.points ∧
      A.coset g * ↑A.points = A.coset g ∧ ↑B.points * A.coset g = A.coset g) ∧
    ∀ (C : LeviSpace θ) (g h : rationalPoints G),
      A.Transports B g → B.Transports C h →
        A.Transports C (h * g) ∧ B.coset h * A.coset g = A.coset (h * g)

end Langlands.Endoscopy.MW
