import Langlands.Endoscopy.GlobalPacket.Exhaustion.OrdinaryDetection
import Langlands.Stabilization.Global.HeckeLevels

/-! # Approximation at ordinary Hecke levels -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Stabilization.Global Langlands.Automorphic.GroupSchemeFunctions

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]

/-- Keep the finite set of places together with each locally invariant test. -/
abbrev LevelTest (D : HeckeData F G) (σ : HeckeData.Symmetries F G)
    (L : ∀ p : FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p))) :=
  Σ S : Finset (FinitePlace F), ↥(D.atLevel L S ⊓ D.symmetric σ)

/-- Smooth compactly supported adelic functions are approximable in `L¹` by ordinary
Hecke tests. In particular the tests at cofinal levels approximate local kernels. -/
def HeckeKernelsStatement : Prop :=
  HeckeLevelsStatement →
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] {d : ℕ}, SmoothOfRelativeDimension d G.X.hom →
    ∀ D : HeckeData F G, D.X = ⊥ → D.θ = .refl _ →
    (∀ h : AdelicGroupPoints F G → ℂ, IsAdelicTestFunction F G h →
      ∀ ε : ℝ, 0 < ε → ∃ f : D.space, (∫ x, ‖f.val x - h x‖ ∂Measure.haar) < ε) ∧
    ∀ L : ∀ p : FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p)),
      D.CompatibleLevels L →
      ApproximatesLocalKernels Measure.haar
        (fun j : LevelTest D (fun _ => .refl _) L => j.1) (fun j => j.2.val)

end Langlands.Endoscopy.GlobalPacket.Exhaustion
