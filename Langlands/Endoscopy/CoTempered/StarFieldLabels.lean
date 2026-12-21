import Langlands.Endoscopy.CoTempered.StarInitialRows
import Langlands.Endoscopy.CoTempered.StarField
import Langlands.Endoscopy.CoTempered.SwapLabels

/-! # Tempered and ordinary labels on a common Weil basis -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.FiniteRepresentation
open Langlands.VirtualRepresentation.Weil ExactCoefficients
open scoped Classical

universe u g r i o w t v k a l

/-- Label a tempered block by exchanging its special linear factors and
reading the irreducible Weil class on the norm graph. The default branch
allows the table to be indexed also at keys outside the tempered range. -/
def StarFieldModels.temperedLabels {V : Type t} [Group V] [TopologicalSpace V]
    {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,r,o} K}
    {P : StarPlace.{u,t} V} (M : StarFieldModels P B) (s : Equiv.Perm B.C.Block)
    {W : Type w} (name : P.Label → W) (other : W) : TableLabels B W where
  label x j :=
    let b := s ((B.P x).block j)
    let ρ : ContinuousObjects.{u,0} (weilSubgroup P.F P.E) :=
      ⟨_, wdWeil_matrixContinuous (m := ⟨B.C.lDim b, B.C.lPos b⟩)
        (artinNorm P.F P.E) (M.first b)⟩
    (if h : ρ.val.IsIrreducible then name (basisOf ρ h) else other, B.C.arthurDim b)

/-- Block and segment labels for the scalar relation, using the same basis
as the chosen presentation and a single permutation of the block catalog. -/
def StarFieldLabelsStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators} {W : Type w}
    {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok)
    (M : StarFieldModels (c.X.D.factors.place c.T.base) B)
    (s : Equiv.Perm B.C.Block) (_A : PacketCoordinates B),
    (∀ x, B.Presents x) → (∀ x, ExchangesAt B x s) →
    ∀ h : Function.Surjective c.blocks.basis,
    let name := (Equiv.ofBijective c.blocks.basis ⟨c.blocks.basis.injective,h⟩).symm
    let L := M.temperedLabels s name c.X.block
    BlockTraceCatalog B ∧
    (∀ x : Key K, LinearIndependent ℂ (fun b : B.C.Block => fun z =>
      Matrix.trace ((B.block x.G x.field_eq b).val z).val)) ∧
    (∀ x : Key K, Nonempty (StarCoordinates c.X.D.factors x.G c.T.base) ∧
      (x.G.Tempered x.ψ → ∀ e : StarCoordinates c.X.D.factors x.G c.T.base,
        Nonempty (TemperedBlockLabels L c.blocks.basis x e))) ∧
    ∃ Z : InitialSegmentLabels c, Z.f c.mark.ρ = c.X.block ∧
      ∀ b, matrixConstituents (c.mark.ordinary.weil b) = {c.blocks.basis (Z.f b)}

end Langlands.Endoscopy.CoTempered
