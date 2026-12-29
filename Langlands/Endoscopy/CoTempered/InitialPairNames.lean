import Langlands.Endoscopy.CoTempered.StarInitialRows
import Langlands.Endoscopy.CoTempered.GoodPartValues

/-! # Reading tempered block labels across packet keys -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil
universe t v k i g r o w u

namespace InitialPairNames
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w}

/-- The same labels identify the same catalog blocks, even when the two
parameters have different standard degrees. -/
structure Names (L : TableLabels B W) (rank : W → ℕ) : Prop where
  reads : ∀ x y : Key K, x.G.Tempered x.ψ → y.G.Tempered y.ψ → ∀ j k,
    L.label x j = L.label y k ↔ (B.P x).block j = (B.P y).block k
  dim : ∀ x : Key K, x.G.Tempered x.ψ → ∀ j,
    B.C.dim ((B.P x).block j) = rank (L.label x j).1 * (L.label x j).2

end InitialPairNames

/-- The table comparison uses a single Weil basis and reads characters
in compatible coordinates on every tempered key. -/
def InitialPairNamesStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w} {F : StarFactors.{u}}
    {base : V ≃ₜ* Langlands.Weil.Local.localWeilGroup F.F}
    (basis : W ↪ IrreducibleBasis.{u,0} (weilSubgroup F.F F.E))
    (L : TableLabels B W) (rank : W → ℕ), BlockTraceCatalog B →
    (∀ b, rank b = (basis b).1.val) →
    (∀ x : Key K, Nonempty (StarCoordinates F x.G base)) →
    (∀ x : Key K, x.G.Tempered x.ψ → ∀ e : StarCoordinates F x.G base,
      Nonempty (TemperedBlockLabels L basis x e)) → InitialPairNames.Names L rank

end Langlands.Endoscopy.CoTempered
