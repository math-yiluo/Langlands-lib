import Langlands.Endoscopy.CoTempered.StarJacquetAction
import Langlands.Endoscopy.CoTempered.StarInitialRows

/-! # Shortening in the coordinates of the Weil basis -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil
open scoped Classical
universe t v k i g r o w u a

/-- Given a tempered realization of the lowered multiset in the same family,
recover the occurrence map, the degree formula and the endpoint of every
possible iterated Jacquet functor of the indicated order. -/
def StarJacquetCutStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {E : Type a} [Field E] [TopologicalSpace E]
    {W : Type w} [DecidableEq W] (D : TableJacquetData B E W), D.Tower → BlockTraceCatalog B →
    ∀ {F : StarFactors.{u}} {base : V ≃ₜ* Langlands.Weil.Local.localWeilGroup F.F}
      (basis : W ↪ IrreducibleBasis.{u,0} (weilSubgroup F.F F.E)) (L : TableLabels B W)
      (σ : TableOcc B) (ρ : W) (d : ℕ), 2 ≤ d → D.rank ρ = (basis ρ).1.val →
    ∀ (y : Key K), y.G.Tempered y.ψ → (B.P y).bad = 0 → σ.key.G.SameFamily y.G →
    ∀ {e : StarCoordinates F σ.key.G base} {e' : StarCoordinates F y.G base},
    TemperedBlockLabels L basis σ.key e → TemperedBlockLabels L basis y e' →
    Finset.univ.val.map (L.label y) = lowerBlocks ρ d (σ.param L) →
    let n := (σ.param L).count (ρ,d)
    ∃ C : TableShortening L σ ρ d, C.key = y ∧
      σ.key.G.degree = y.G.degree + n * (2 * D.rank ρ) ∧
      ∀ M, D.Reaches ρ (B.P σ.key).group n M → M = (B.P C.key).group

end Langlands.Endoscopy.CoTempered
