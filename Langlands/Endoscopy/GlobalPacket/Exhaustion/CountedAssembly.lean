import Langlands.Endoscopy.GlobalPacket.Exhaustion.CountedPacket
import Langlands.Endoscopy.GlobalPacket.Exhaustion.SimpleAssembly

/-! # Multiplicity and equivariance in the same closed parameter fibres -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Stabilization.Global
open Langlands.Stabilization.Global.HeckeSpectrum Langlands.TraceFormula
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
open Packet Parameter.GlobalGL
universe u v r w m n q b d

variable {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E]
  [Algebra F E] [CompactSpace (AdeleQuotient E)] {N : ℕ} {c : E ≃+* E}
  {T : Target F N E c} {C : CuspidalData.{u}} (S : Source T C)
  (G : HeckeSimple F E C N) (M : LinearParameters C N → LocalPacket.{v,w+1,r,0,0,w} G.X)

/-- This condition is on the packets before applying any test or choosing
integrated operators. Only the even special orthogonal target permits a twist. -/
def PresentedFamily : Prop :=
  (T.outer = false → ∀ i g, G.σ i g = g) ∧
  (∀ ψ, S.Admissible ψ → ∃ (a : S.Presentation ψ)
    (B : CountedPacket.{v,r,w,m,n,q} G.X G.σ T a.blocks a.degree_eq),
      B.Compares ∧ M ψ = B.packet) ∧
  (∀ ψ, S.Absent ψ → IsEmpty (M ψ).C)

/-- Equality of occurrence models includes all packet fields and the
integrated actions used in the global isometry. -/
def CountedFamily (π : ∀ ψ, (M ψ).Actions G.σ) : Prop :=
  (∀ ψ, (M ψ).Genuine (π ψ)) ∧ ∀ ψ,
    (S.Admissible ψ → ∃ (a : S.Presentation ψ)
      (B : CountedPacket.{v,r,w,m,n,q} G.X G.σ T a.blocks a.degree_eq)
      (τ : B.packet.Actions G.σ), B.Compares ∧ M ψ = B.packet ∧ B.packet.Genuine τ ∧
        (M ψ).model (π ψ) = B.canonical τ ∧ B.Count τ) ∧
    (¬ S.Admissible ψ → IsEmpty (M ψ).C ∧ IsEmpty ((M ψ).model (π ψ)).Index)

variable {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  [MeasurableSpace A] [BorelSpace A] {κ : Type} (H : HeckeLevi G.X A κ)
  [Fintype κ] [_regular : ∀ l, Fintype (RegularClass (H.family.levi l))]
  (I : ℝ → G.X.D.space →ₗ[ℂ] ℂ) {J : Type} (Y : HeckeSystem G.X J)
  (rows : LinearParameters C N → Y.Classes)

/-- At a proper parameter retain the proper comparison on all sufficiently
large levels. In particular the level `V ∪ S₀` is available. -/
def ProperComparison : Prop := ∀ ψ, S.Proper ψ → ∀ (Z : Finset (FinitePlace F))
    (h : G.X.V ⊆ Z), (M ψ).S₀ ⊆ Z →
  (M ψ).ProperAt.{v,w+1,r,0,0,w,b,d} G.D G.T.transfer.val (G.P.t ψ) (G.P.c ψ) H Y (rows ψ) G.σ h

def Matched (π : ∀ ψ, (M ψ).Actions G.σ) : Prop := ∀ ψ,
  ((M ψ).model (π ψ)).Matches G.D G.T.transfer.val (G.P.t ψ) (G.P.c ψ) H (I (G.P.t ψ)) Y (rows ψ)

/-- Keep the original display for the closed fibres, including vanishing of
all fibres outside the arithmetic discrete range. -/
def CountedConclusion (D₀ : HeckeDiscrete G.X) (π : ∀ ψ, (M ψ).Actions G.σ) : Prop :=
  let G₀ := { G with D := D₀ }
  CountedFamily.{u,v,r,w,m,n,q} S G M π ∧ Matched G M H I Y rows π ∧
  Assembled G₀ (fun ψ => (M ψ).model (π ψ)) ∧
  ∀ ψ, ¬ S.Admissible ψ → G₀.inside ψ = ⊥

/-- On two displays, use local transfer and the analytic site comparison.
On one display, the second implication starts with matching actions directly. -/
def CountedAssemblyStatement : Prop :=
  DiscreteRangeStatement.{u} → BlockModelsStatement.{v,w+1,r,w,w+1} →
  SelectionTestStatement.{0,v,0,w+1,r} → EvenOrbitStatement.{0} →
  ∀ {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E]
    [Algebra F E] [CompactSpace (AdeleQuotient E)] {N : ℕ} {c : E ≃+* E}
    {T : Target F N E c} {C : CuspidalData.{u}} (S : Source T C)
    (G : HeckeSimple F E C N) (M : LinearParameters C N → LocalPacket.{v,w+1,r,0,0,w} G.X)
    {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A] {κ : Type} (H : HeckeLevi G.X A κ)
    [Fintype κ] [_regular : ∀ l, Fintype (RegularClass (H.family.levi l))]
    (I : ℝ → G.X.D.space →ₗ[ℂ] ℂ) {J : Type} (Y : HeckeSystem G.X J)
    (rows : LinearParameters C N → Y.Classes),
    PresentedFamily.{u,v,r,w,m,n,q} S G M → ProperComparison.{u,v,r,w,b,d} S G M H Y rows →
    LocalInvolutions G.X.D G.σ G.X.U.K →
    (∀ D₀ : HeckeDiscrete G.X, SiteComparison.{u,v,w+1,r,0,0,w,b,d} G D₀ H I Y rows →
      HeckeData.Covers G.X.U.K → (∀ i, G.X.D.CompactAt i) →
      (∀ ψ, ¬ S.Proper ψ → (M ψ).Transfers.{v,w+1,r,0,0,w,b,d}
        G.D G.T.transfer.val (G.P.t ψ) (G.P.c ψ) H Y (rows ψ) G.σ) →
      ∃ π, CountedConclusion.{u,v,r,w,m,n,q} S G M H I Y rows D₀ π) ∧
    (AssemblyTheorems.{u,v,w+1,r,0,0,w,b,d} →
      ∀ (R : ℝ → G.X.U.LevelParts G.X.D) (Z : ℝ → Y.Classes),
        AssemblyInputs G H I R Y Z → (∀ ψ, rows ψ = Z (G.P.t ψ)) →
      ∀ {L : Type} (V : L → Finset (FinitePlace F)) (k : L → G.X.D.symmetric G.σ),
        ApproximatesLocalKernels Measure.haar V (fun j => (k j).val) →
      ∀ π : ∀ ψ, (M ψ).Actions G.σ, (∀ ψ, (M ψ).Realizes (π ψ)) → Matched G M H I Y rows π →
        CountedConclusion.{u,v,r,w,m,n,q} S G M H I Y rows G.D π)

end Langlands.Endoscopy.GlobalPacket.Exhaustion
