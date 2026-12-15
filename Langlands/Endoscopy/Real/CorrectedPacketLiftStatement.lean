import Langlands.Endoscopy.Real.RefinedComponentDescentStatement
import Langlands.Endoscopy.Real.OuterPacketSumStatement

/-! # The one-sided correction to a disconnected packet lift -/

noncomputable section

open MeasureTheory SemidirectProduct Langlands.RealReductive

namespace Langlands.Endoscopy.Real

universe u v w s t d i

section
variable {G : Type u} [Group G] [TopologicalSpace G] {A : Type v} [Group A]
  [TopologicalSpace A] {φ : A →* MulAut G} {D : Type d} [Group D] {C : Type t} [Group C]
  (p : D →* C) (q : C →* A) (ε : A →* ℂˣ) (η : q.ker →* ℂˣ)
  (R : ComponentExtension (q.comp p) (η.comp (componentKernelMap p q)) →
    HilbertRepresentation.{max u v,s} (G ⋊[φ] A))

/-- Keep the ordinary label `ρ` and choose the representative at the inflated
`ε`-twist of `ρ` in the uncorrected correspondence. -/
def correctedLift (ρ : ComponentExtension q η) : HilbertRepresentation.{max u v,s} (G ⋊[φ] A) :=
  R ((ρ.twist ε).inflate p)

/-- The resulting representative is equivalent to the twist of the old one
at the same label, and the corrected lift still separates labels. -/
def HasCorrectedLift (π : HilbertRepresentation.{u,w} G) : Prop :=
  IsSeparatedPacketLift π (correctedLift p q ε η R) ∧
    ∀ ρ : ComponentExtension q η,
      ∃ e : (R (ρ.inflate p)).Space ≃L[ℂ] (correctedLift p q ε η R ρ).Space,
        ∀ g x, (correctedLift p q ε η R ρ).action g (e x) =
          (ε g.right : ℂ) • e ((R (ρ.inflate p)).action g x)
end

/-- Change from a raw refined lift to a corrected ordinary lift. The factor
on the stable sum is the character at the operator component. -/
def CorrectedPacketLiftStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] {A : Type v} [Group A]
    [TopologicalSpace A] {φ : A →* MulAut G} {D : Type d} [Group D] {C : Type t} [Group C]
    (p : D →* C), Function.Surjective p → ∀ (q : C →* A) (ε : A →* ℂˣ)
    {I : Type i} [Fintype I] (η : I → q.ker →* ℂˣ) (π : I → HilbertRepresentation.{u,w} G)
    (R : ∀ k, ComponentExtension (q.comp p) ((η k).comp (componentKernelMap p q)) →
      HilbertRepresentation.{max u v,s} (G ⋊[φ] A)),
    (∀ k, IsSeparatedPacketLift (π k) (R k)) →
    (∀ k, HasCorrectedLift p q ε (η k) (R k) (π k)) ∧
    ∀ (H : Subgroup G) [MeasurableSpace H] [BorelSpace H] (μ : Measure H) (f : G → ℂ)
      (r : D) (z : ℂ),
      HasStableCosetSum (fun k => (η k).comp (componentKernelMap p q)) π R H μ f r z ↔
        HasStableCosetSum η π (fun k => correctedLift p q ε (η k) (R k)) H μ f (p r)
          ((ε (q (p r))⁻¹ : ℂ) * z)

end Langlands.Endoscopy.Real
