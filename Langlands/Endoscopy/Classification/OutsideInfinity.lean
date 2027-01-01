import Langlands.Stabilization.Global.HeckeIdentityTest
import Langlands.Stabilization.Global.HeckeSeparation

/-! # The joint infinite tests in the complementary product -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Stabilization.Global Langlands.Automorphic.GroupSchemeFunctions
namespace Langlands.Endoscopy.Classification

namespace Late
variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]

/-- Joint infinite tests taken from ordinary Hecke functions. -/
abbrev archTests (D : HeckeData F G) := D.infiniteTests (fun _ => .refl _)

/-- Insert a finite level indicator. The level can be unrestricted in the
finitely many directions in which separate packet tests will be inserted. -/
def withLevel (V : OpenSubgroup (FiniteAdelicGroupPoints F G))
    (h : InfiniteAdelicGroupPoints F G → ℂ) (x : AdelicGroupPoints F G) : ℂ :=
  if finite F G x ∈ V then h (infinite F G x) else 0

end Late

/-- Separate points from the identity at infinity. A compact finite level
also gives an ordinary Hecke function for every joint infinite test. -/
def OutsideInfinityStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    (D : HeckeData F G), IsConnectedReductive G → D.X = ⊥ → D.θ = .refl _ →
    (∀ h ∈ Late.archTests D, Continuous h ∧ HasCompactSupport h ∧
      ∀ V : OpenSubgroup (FiniteAdelicGroupPoints F G),
        IsAdelicSmoothFunction F G (Late.withLevel V h) ∧
        (∃ b, D.HasBound b (Late.withLevel V h)) ∧
        (IsCompact (V : Set (FiniteAdelicGroupPoints F G)) → Late.withLevel V h ∈ D.space)) ∧
    (∃ h : InfiniteAdelicGroupPoints F G → ℝ, Continuous h ∧ HasCompactSupport h ∧
      (∀ x, 0 ≤ h x) ∧ h 1 = 1 ∧ (fun x => (h x : ℂ)) ∈ Late.archTests D) ∧
    ∀ x : InfiniteAdelicGroupPoints F G, x ≠ 1 →
      ∃ m : InfiniteAdelicGroupPoints F G → ℝ, Continuous m ∧ m x ≠ m 1 ∧
        ∀ h ∈ Late.archTests D, (fun y => (m y : ℂ) * h y) ∈ Late.archTests D

end Langlands.Endoscopy.Classification
