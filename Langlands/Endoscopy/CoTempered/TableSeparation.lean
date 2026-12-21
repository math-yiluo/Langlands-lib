import Langlands.Endoscopy.CoTempered.StarInitialRows

/-! # Separation of tempered occurrences within a classical family -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil ExactCoefficients

universe u g r i o w t v k

/-- Common labels identify the key within a family, and generator values then
identify the occurrence if the packet pairing is injective. -/
def TableSeparationStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w} (L : TableLabels B W)
    {F : StarFactors.{u}} {base : V ≃ₜ* Langlands.Weil.Local.localWeilGroup F.F}
    {basis : W ↪ IrreducibleBasis.{u,0} (weilSubgroup F.F F.E)}
    (x y : TableOcc B) {e : StarCoordinates F x.key.G base}
    {e' : StarCoordinates F y.key.G base},
    BlockTraceCatalog B → B.Presents x.key → B.Presents y.key →
    TemperedBlockLabels L basis x.key e → TemperedBlockLabels L basis y.key e' →
    x.key.G.SameFamily y.key.G → x.param L = y.param L →
    x.key = y.key ∧ (Function.Injective (B.packet x.key).pairing →
      (∀ b d, (b,d) ∈ x.param L → x.gen L b d = y.gen L b d) → x = y)

end Langlands.Endoscopy.CoTempered
