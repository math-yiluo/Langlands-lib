import Langlands.Endoscopy.Generic.TensorCoefficient
import Langlands.Endoscopy.Generic.ClassicalComparison
import Langlands.Endoscopy.Generic.GermSymmetry
import Langlands.Endoscopy.Tempered.OrbitalTransferStatement

/-! # Invariant fibers and symmetries of the product expansion -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Tempered HarmonicAnalysis MeasureTheory ClassicalPacket

universe g i j v w o p k l

/-- The product cone is cut out by the two lists of invariants together.
The two actions on regular distributions are independent. -/
def TensorFiberStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (ψ : UnitaryAdditiveCharacter F)
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure]
    {H : Type g} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (ν : Measure H) [ν.IsHaarMeasure]
    {I : Type i} {J : Type j} (π : CharacterFamily.{g,i,v} G I) (σ : CharacterFamily.{g,j,w} H J)
    (adm : ∀ i j, IsAdmissible (MixedProductTensor.external (π.rep i) (σ.rep j)))
    (irr : ∀ i j, (MixedProductTensor.external (π.rep i) (σ.rep j)).IsIrreducible)
    {O : Type o} {P : Type p} [Fintype O] [Fintype P]
    (A : GermModel.{g,i,v,o,k} ψ μ π O) (B : GermModel.{g,j,w,p,l} ψ ν σ P)
    (T : TensorExpansion adm irr A B)
    [ContinuousSMul G A.Y] [ContinuousSMul H B.Y]
    [SMulCommClass G F A.Y] [SMulCommClass H F B.Y]
    {m n : ℕ} (f : A.Y → Fin m → F) (h : B.Y → Fin n → F),
    A.D.InvariantFiber (G := G) f → B.D.InvariantFiber (G := H) h →
    ∃ (_ : ContinuousSMul (G × H) T.model.Y) (_ : SMulCommClass (G × H) F T.model.Y),
      T.model.D.InvariantFiber (G := G × H)
        (fun x : A.Y × B.Y => Fin.append (f x.1) (h x.2)) ∧
      ∀ (c : G ≃ₜ* G) (d : H ≃ₜ* H), A.Symmetry c → B.Symmetry d →
        T.model.Symmetry (productAut c d)

end Langlands.Endoscopy.Generic

#check Langlands.Endoscopy.Generic.TensorFiberStatement
