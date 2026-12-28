import Langlands.Endoscopy.CoTempered.InitialSites
import Langlands.Endoscopy.CoTempered.StarTensorLabels
import Langlands.Endoscopy.CoTempered.TableDerivative
import Langlands.Representation.Mirabolic.MixedProducts
import Langlands.Representation.Smooth.FiniteLengthGrothendieckTransport

/-! # Reading a Jacquet column in the fiber of a specified Levi -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification GeneralLinear SmoothRep MixedProductTensor
open SmoothRep.IrreducibleGrothendieckProof VirtualRepresentation StarTableQuotient
open scoped Classical
universe t v k i g r o u w
set_option maxHeartbeats 1500000

namespace InitialFiber
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K}

/-- Restrict to the residual group, then restore the prescribed factors. -/
def read {H : B.C.G} {M : Type g} [Group M] [TopologicalSpace M]
    (tag : B.S.Irr H → SmoothRep.IrreducibleIsoClass.{0,g,r} ℂ M) :
    (TableIrr B →₀ ℕ) →ₗ[ℕ] SmoothRep.IrreducibleLattice.{0,g,r} ℂ M :=
  (Finsupp.linearCombination ℕ (fun τ => generator (tag τ))).comp (Finsupp.lcomapDomain (tableFiber B H) (tableFiber B H).injective)

/-- The simple model used for counting along this Levi. -/
def datum {E : Type u} [Field E] [TopologicalSpace E] {H H' : B.C.G} {n : ℕ}
    (L : TableLevi B E H H' n) (ρ : SmoothRep.{0,u,r} ℂ (GeneralLinear n E)) (τ : B.S.Irr H') :=
  SmoothRep.pullback L.equiv (externalObj (ρ,(B.Y.group H').model τ))
end InitialFiber
open InitialFiber

/-- The prescribed tensor classes are detected on any admissible finite-length
module of the Levi. On the Jacquet module the corresponding filtered vector
is exactly the table column read in this fiber. -/
def InitialFiberStatement : Prop :=
  StarCuspidalSliceStatement.{u,g,r} → StarProductQuotientStatement.{u,g,r} →
  StarTensorLabelsStatement.{t,v,k,i,g,r,o,u} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {E : Type u} [Field E] (T : LocalFieldData E),
    letI := T.topology
    ∀ {W : Type w} (D : TableJacquetData B E W) (N : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)),
    D.Actual N → ∀ (b : W) (d : ℕ), 0 < D.rank b → (D.seg b d).IsIrreducible →
    IsSupercuspidal (D.seg b d).representation →
    ∀ {H H' : B.C.G} (L : TableLevi B E H H' (D.rank b)), D.levi H (D.rank b) H' = some L →
    ∃ hs : ∀ τ, (datum L (D.seg b d) τ).IsIrreducible,
      let tag := fun τ => irreducibleIsoClass (datum L (D.seg b d) τ) (hs τ)
      Function.Injective tag ∧
      (∀ X : SmoothRep.{0,g,r} ℂ L.M, X.HasFiniteLength → X.IsAdmissible →
        InitialProjection.Detects X (Set.range tag)) ∧
      ∀ π : B.S.Irr H, let J := jacquet L ((B.Y.group H).model π)
        ∀ h : J.HasFiniteLength, (compositionFactors ⟨J,h⟩).filter (fun c => c ∈ Set.range tag) =
          InitialFiber.read tag (N b d (Finsupp.single ⟨H,π⟩ 1))

end Langlands.Endoscopy.CoTempered
