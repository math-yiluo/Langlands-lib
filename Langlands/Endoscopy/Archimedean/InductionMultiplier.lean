import Langlands.Endoscopy.Archimedean.LiftInduction

/-! # Unitary character changes on normalized induction -/

noncomputable section
open Langlands.RealReductive

namespace Langlands.Endoscopy.Archimedean

universe d u v w

variable {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {X : Type v} {B : TwistedSpace G X} {ω ω' : G →* ℂ}

/-- Imaginary parameter for the modifying character on the split component. -/
def Multiplier.IsShift (C : Multiplier B ω ω') (P : ParabolicPair R) (μ : P.ComplexDual) : Prop :=
  ∀ Y, (μ Y).re = 0 ∧ C.char (P.splitPartExp Y) = Complex.exp (μ Y)

namespace NormalizerLift
open Langlands.Endoscopy.Archimedean.Induction

variable (p : NormalizerLift.{u,v,w} B ω) (C : Multiplier B ω ω') (hc : ∀ γ, ‖C.factor γ‖ = 1)
  (P : ParabolicPair R) (hP : P.leviSubgroup = p.levi) (ν μ : P.ComplexDual)

/-- The space isometry from the original induction to the modified one. -/
abbrev Modification := (p.inducedRep P hP ν).Space ≃ₗᵢ[ℂ]
  ((p.modify C hc).inducedRep P hP (ν + μ)).Space

/-- The inverse character on sections gives a unitary comparison. The two
section formulas specify it on, and onto, the dense subspaces. -/
structure IsModification (V : p.Modification C hc P hP ν μ) : Prop where
  forward : ∀ F : sections P (p.zeroLeviRep P hP) ν,
    ∃ D : sections P ((p.modify C hc).zeroLeviRep P hP) (ν + μ),
      (∀ x, D.val x = C.char x⁻¹ • F.val x) ∧
      V (embed P (p.zeroLeviRep P hP) ν F) = embed P ((p.modify C hc).zeroLeviRep P hP) (ν + μ) D
  backward : ∀ D : sections P ((p.modify C hc).zeroLeviRep P hP) (ν + μ),
    ∃ F : sections P (p.zeroLeviRep P hP) ν,
      (∀ x, D.val x = C.char x⁻¹ • F.val x) ∧
      V (embed P (p.zeroLeviRep P hP) ν F) = embed P ((p.modify C hc).zeroLeviRep P hP) (ν + μ) D
  intertwines : ∀ g x, ((p.modify C hc).inducedRep P hP (ν + μ)).action g (V x) =
    C.char g • V ((p.inducedRep P hP ν).action g x)

end NormalizerLift

/-- A unitary multiplier has an imaginary shift for each parabolic. It acts
on the normalized inductions by a unique comparison on sections and preserves
the commutant dimension test. -/
def InductionMultiplierStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup 𝔸 G} {X : Type v} {B : TwistedSpace G X} {ω ω' : G →* ℂ}
    (C : Multiplier B ω ω') (hc : ∀ γ, ‖C.factor γ‖ = 1) (p : NormalizerLift.{u,v,w} B ω)
    (P : ParabolicPair R) (hP : P.leviSubgroup = p.levi),
    (∃ μ, C.IsShift P μ) ∧ ∀ ν μ, C.IsShift P μ →
      (∃! V, p.IsModification C hc P hP ν μ V) ∧
      (FullCommutant P ((p.modify C hc).onLevi P hP) (ν + μ) ↔
        FullCommutant P (p.onLevi P hP) ν) ∧
      ((∀ Y x, (p.onLevi P hP).action (P.splitPartExp Y) x = Complex.exp (ν Y) • x) →
        ∀ Y x, ((p.modify C hc).onLevi P hP).action (P.splitPartExp Y) x =
          Complex.exp ((ν + μ) Y) • x)

end Langlands.Endoscopy.Archimedean
