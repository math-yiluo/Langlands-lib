import Langlands.Endoscopy.Weighted.RootInduction
import Langlands.Endoscopy.Weighted.OrdinaryEvaluation

/-! # The ordinary class character at an endoscopic parameter -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.AlgebraicGeometry GroupScheme Nonstandard GeometricLie

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Γ : Type*} [Group Γ] [Finite Γ] {D : BasedDatum}
  {π : UnramifiedQuotient F Γ} {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {C : LocalLevi π σ M} {e : V ≃ₗ[ℝ] RealCocharacters D}

namespace RootInduction

variable (E : RootInduction ρ σ S M) (U : LocalLieFamily C e)

/-- Evaluation on the common cocharacter lattice for a transporter
from the pinned base point to the representative. -/
def inverseValue (y : D.Y) : ℂ := E.κ⁻¹ (Multiplicative.ofAdd y)

/-- The weight on rational classes must agree in every chart over every
representative of the endoscopic orbit. -/
def IsCharacter (b : RegularParameter π ρ S) (w : (U.family.data (E.image b)).C → ℂ) : Prop :=
  ∀ X : ToralPoint D (SeparableClosure F), toralOrbit S X = b.val →
    Nonempty (U.OrdinaryChart (E.image b) X) ∧
    ∀ A : U.OrdinaryChart (E.image b) X, A.Evaluates w E.inverseValue

theorem IsCharacter.unique {E : RootInduction ρ σ S M} {U : LocalLieFamily C e}
    {b : RegularParameter π ρ S} {w v : (U.family.data (E.image b)).C → ℂ}
    (hw : E.IsCharacter U b w) (hv : E.IsCharacter U b v) : w = v := by
  obtain ⟨X, hx⟩ := toralOrbit_surjective S b.val
  obtain ⟨A⟩ := (hw X hx).1
  exact ((hw X hx).2 A).unique ((hv X hx).2 A)

theorem trivial_isCharacter (h : IsLevi D σ M)
    (hw : WeylUnitCentralizerStatement _ C.P.toSplitPinning) (b : RegularParameter π σ M) :
    (trivial h).IsCharacter U b (fun _ => 1) := by
  intro X hx
  refine ⟨LocalLieFamily.OrdinaryChart.nonempty U hw _ X ((trivial h).projects b X hx), ?_⟩
  intro A
  change A.Evaluates _ (fun _ => 1)
  exact A.evaluates_one

end RootInduction

/-- Existence and independence of the ordinary character, with charts
for all representatives of the endoscopic parameter. -/
def InducedCharacterStatement {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type*} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {C : LocalLevi π σ M} {e : V ≃ₗ[ℝ] RealCocharacters D}
    (E : RootInduction ρ σ S M) (U : LocalLieFamily C e) : Prop :=
  IsQuasiSplit C.M → ∀ b : RegularParameter π ρ S,
    ∃! w : (U.family.data (E.image b)).C → ℂ, E.IsCharacter U b w

end Langlands.Endoscopy.Weighted
