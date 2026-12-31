import Langlands.Endoscopy.Archimedean.SplitComplexification
import Langlands.Endoscopy.MW.WeylParametersProof

/-! # Transport on the complexified split dual of a twisted Levi -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj Pointwise

namespace Langlands.Endoscopy.Archimedean

open MW MW.LeviSpace PW

universe u

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
  {A B D : LeviSpace θ} {n m k : ℕ}

/-- Coordinates on the real cocharacter space of the twisted split center. -/
structure SplitChart (A : LeviSpace θ) (n : ℕ) where
  center : A.Center
  coord : center.parameters ≃ₗ[ℝ] RealCoordinates n

namespace SplitChart

variable (C : SplitChart A n) (E : SplitChart B m)

/-- The chosen Euclidean norms are compatible along the transporter coset. -/
def Orthogonal (s : Set (rationalPoints G)) : Prop :=
  ∀ (p : ParameterMap C.center E.center s) x, ‖E.coord (p.linear x)‖ = ‖C.coord x‖

/-- In orthonormal coordinates the inverse dual map agrees on the real form
with the map induced by conjugation on cocharacters. -/
def Induces (s : Set (rationalPoints G)) (u : Parameter n ≃ₗᵢ[ℂ] Parameter m) : Prop :=
  ∀ (p : ParameterMap C.center E.center s) x,
    u (realInclusion (C.coord x)) = realInclusion (E.coord (p.linear x))

/-- Evaluation of a complex parameter on a real split direction. -/
def eval (z : Parameter n) (x : C.center.parameters) : ℂ :=
  ∑ i, z i * realInclusion (C.coord x) i

end SplitChart

/-- Compatible real charts determine the complex transport, with the evaluation,
identity and composition laws. -/
def LeviParameterTransportStatement : Prop :=
  ∀ {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
    {A B : LeviSpace θ} {n m : ℕ} (C : SplitChart A n) (E : SplitChart B m)
    (s : Set (rationalPoints G)), s ∈ A.weyl B → C.Orthogonal E s →
    (∃! u : Parameter n ≃ₗᵢ[ℂ] Parameter m, C.Induces E s u) ∧
    (C.Induces C (↑A.points) (LinearIsometryEquiv.refl ℂ _)) ∧
    ∀ u : Parameter n ≃ₗᵢ[ℂ] Parameter m, C.Induces E s u →
      (∀ z, realPart (u z) = u (realPart z)) ∧
      (∀ (p : ParameterMap C.center E.center s) z x, E.eval (u z) (p.linear x) = C.eval z x) ∧
      ∀ {D : LeviSpace θ} {k : ℕ} (H : SplitChart D k) (t : Set (rationalPoints G)),
        t ∈ B.weyl D → ∀ v : Parameter m ≃ₗᵢ[ℂ] Parameter k, E.Induces H t v →
          C.Induces H (t * s) (u.trans v)

end Langlands.Endoscopy.Archimedean
