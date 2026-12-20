import Langlands.Endoscopy.CoTempered.HighlyNonTemperedStar
import Langlands.Representation.Filtration.MultiplicityStatement

/-! # The even Arthur length in the standard-module diagram -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open Langlands.Endoscopy.Classification

universe u g r i o l

/-- The second row is the sorted induction from the original tempered
representation `τ₀`, with the same ordering and parabolic as in `R`. -/
def OriginalTemperedRow {D : StarData.{u,g,r,i,o}} {Λ : Type l}
    {S : StandardModules.{g,r,l} Λ} {ρ : Λ} (R : HNTRealization D S ρ)
    (M : StarMaps D) : Prop :=
  ∃ σ : D.residual.group.Irr.{g,r},
    (⟨D.residual.group, σ⟩ : Σ K : LocalGroup.{g}, K.Irr.{g,r}) = ⟨R.K₀, R.τ₀⟩ ∧
    Nonempty (M.P₂.act.Equiv (R.induced.ind σ))

/-- Omission of the second row when `κ = 1/2`. The realization of the
sorted induction does not prescribe the map from the selected module. -/
def EvenRowStatement : Prop :=
  ∀ {D : StarData.{u,g,r,i,o}} {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {ρ : Λ}
    (R : HNTRealization D S ρ) (M : StarMaps D),
    Even D.b → OriginalTemperedRow R M →
    HasJordanHolderMultiplicity (Rep.of D.std.act) D.π.obj 1 →
    HalfSegment.kappaTwice D.factors.b = 1 ∧
    (∀ s ∈ HalfMultisegment.gl ρ D.factors.a D.factors.b, s.mid ≠ 0) ∧
    Function.Surjective M.into ∧
    (M.Specialization →
      (∀ f, M.top f = f) ∧ Set.range M.vertical = Set.range D.incl ∧
      ∀ c : ℂ, (∀ f, M.paired (M.vertical f) = c • M.vertical (M.top f)) ↔
        (∀ v, M.paired (D.incl v) = c • D.incl v))

end Langlands.Endoscopy.CoTempered.MainDiagram
