import Langlands.Endoscopy.CoTempered.ArthurInversionLine

/-! # Regrouping the weights of a regular Arthur line -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open GenericIntertwining Langlands.LocalFactor Langlands.LocalFactor.CommonClosure
open Langlands.LocalFactor.CommonClosureSpectral Langlands.LocalFactor.CommonClosureWeilDeligne
open Langlands.LocalFactor.NonabelianSystem Langlands.VirtualRepresentation

universe u v g h d

namespace ArthurInversions
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (X Y : ArthurInversions.{u,v} F E)

/-- Each coarse weight is the direct sum of its fine weights, with a single
shift on the fibre. The two sets of root labels correspond independently. -/
def Refines : Prop :=
  (∃ (n : Y.I → ℕ) (e : (Σ i, Fin (n i)) ≃ X.I),
    ∀ i, (∀ j, X.shift (e ⟨i,j⟩) = Y.shift i) ∧
      Nonempty (WeilDeligneRepresentation.Equiv (Y.pair i)
        (WeilDeligneRepresentation.directSum (fun j : Fin (n i) => X.pair (e ⟨i,j⟩))))) ∧
  ∃ a : X.R ≃ Y.R, ∀ i, X.lam i = Y.lam (a i)

end ArthurInversions

/-- Preserve the actual regular spectral points under refinement. A common
refinement consequently suffices for the normalized comparison. -/
def ArthurWeightRefinementStatement : Prop :=
  (∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {e : ReciprocityFamily F} {σ : Assignment.{u,v} F} {law : IsSystem F e σ}
    {ψ : AdditiveCharacter F E} {μ : SelfDualMeasure F E ψ}
    {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {D : Parabolic G} {Q : LeviParabolic D.M}
    {C : ArthurSection D Q} {c : ℂ} {X Y : ArthurInversions.{u,v} F E},
    X.Refines Y → Y.Realizes e σ law ψ μ C c → X.Realizes e σ law ψ μ C c) ∧
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {e : ReciprocityFamily F} {σ : Assignment.{u,v} F} {law : IsSystem F e σ}
    {ψ : AdditiveCharacter F E} {μ : SelfDualMeasure F E ψ}
    {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {D : Parabolic G} {w : Lift D D}
    {H : Type h} [Group H] [TopologicalSpace H] [LocallyCompactSpace H]
    [NonarchimedeanGroup H] {D' : Parabolic H} {w' : Lift D' D'}
    {C : ArthurSection D w.pullback} {B : ArthurSection D' w'.pullback} {c b : ℂ}
    {X Y Z : ArthurInversions.{u,v} F E},
    X.Realizes e σ law ψ μ C c → Y.Realizes e σ law ψ μ B b → Z.Refines X → Z.Refines Y →
    c = b ∧ (∀ z ∈ C.region ∩ B.region, C.factor z = B.factor z) ∧
    ∀ (j : H →* G) (rad : ∀ n : D'.N, j n ∈ D.N) (q : D.P),
      Continuous j → w.rep⁻¹ = q.val * j w'.rep⁻¹ →
      C.CommonMeasure.{g,h,d} B j rad → (C.region ∩ B.region).Nonempty →
      ∃ ι : w'.domain → w.domain,
        (∀ n : D'.N, ι (Quotient.mk _ n) = Quotient.mk _ (⟨j n,rad n⟩ : D.N)) ∧
        C.MatchesWeyl B ι c b

end Langlands.Endoscopy.CoTempered
