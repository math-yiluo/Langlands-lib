import Langlands.Endoscopy.CoTempered.InitialParity
import Langlands.Endoscopy.CoTempered.StarFieldLabels

/-! # Length parity and good support throughout the tempered table -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind InitialLanglands
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open scoped Classical
universe u g r i o w t v k l

/-- Read the parity on every tempered good row from the common field
catalog. Trace on cuspidal support also detects good tempered labels
at the same representation and on residual standard data. -/
def InitialTableParityStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {P : StarPlace.{u,t} V} {W : Type w}
    (M : StarFieldModels P B) (_A : PacketCoordinates B) (s : Equiv.Perm B.C.Block)
    (name : P.Label → W) (other : W),
    Function.Injective name → (∀ x, B.Presents x) → (∀ x, ExchangesAt B x s) →
    (∀ σ : TableOcc B, ∀ b n m,
      (b,n) ∈ σ.param (M.temperedLabels s name other) →
      (b,m) ∈ σ.param (M.temperedLabels s name other) → n % 2 = m % 2) ∧
    ((∀ b, B.C.arthurDim b = 1 → ∃ d, M.Swapped b d) →
      ∀ {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {D : B.Duality}
        {seg : ∀ b : HalfSegment Λ, LRep nonarchimedean (weilSubgroup P.F P.E) (S.size b)},
      StarCuspidalTrace D P S seg →
      (∀ (σ : TableOcc B) (y : Key K) (j : (B.packet y).Occ), y.G.Tempered y.ψ →
        σ.code = ⟨(B.P y).group,(B.packet y).label j⟩ → (B.P y).bad = 0) ∧
      ∀ U : Equiv.Perm (TableIrr B), JacquetHead.Action D U →
        (∀ σ : TableOcc B, ∃ m, ∃ x : TableIrr B, Standard S (U.symm σ.code) m x ∧
          M.sign σ.code.1 = M.sign x.1) →
        (∀ x : TableIrr B, (B.Y.group x.1).Tempered x.2 →
          ∃ y : Key K, y.G.Tempered y.ψ ∧ ∃ j : (B.packet y).Occ,
            x = ⟨(B.P y).group,(B.packet y).label j⟩) →
        ∀ σ : TableOcc B, Supported S (U.symm σ.code))

end Langlands.Endoscopy.CoTempered
