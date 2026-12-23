import Langlands.Endoscopy.CoTempered.StarJacquetTable
import Langlands.Endoscopy.CoTempered.InitialBounded
import Langlands.Endoscopy.CoTempered.TableSeparation

/-! # Odd predecessors before constructing the full Jacquet table -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil
open scoped Classical
universe u g r i o w t v k

/-- The family of a tempered occurrence with the original ambient operators.
Only the code, labels and operators are needed at this stage. -/
def starFamilySpectrum {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w} (L : TableLabels B W)
    (code : Function.Injective (TableOcc.code (B := B)))
    (jac : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)) (σ : TableOcc B) :
    JacquetSpectrum.{w,max t o,max (r+1) g v} W where
  Rep := {x : TableOcc B // σ.key.G.SameFamily x.key.G ∧ σ.key.G.degree % 2 = x.key.G.degree % 2}
  param x := x.val.param L
  gen x := x.val.gen L
  U := TableIrr B
  code := ⟨fun x => x.val.code,fun _ _ h => Subtype.ext (code h)⟩
  jac := jac

/-- The bounded one-pair comparisons suffice at an odd vanishing power.
The restriction conclusion concerns the unrestricted occurrence spectrum. -/
def StarOddRestrictionStatement : Prop :=
  TableSeparationStatement.{u,g,r,i,o,w,t,v,k} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w} [DecidableEq W] (L : TableLabels B W)
    {F : StarFactors.{u}} (base : V ≃ₜ* Langlands.Weil.Local.localWeilGroup F.F)
    (basis : W ↪ IrreducibleBasis.{u,0} (weilSubgroup F.F F.E)),
    BlockTraceCatalog B → (∀ x, B.Presents x) →
    (∀ x : TableOcc B, Function.Injective (B.packet x.key).pairing) →
    (∀ x : TableOcc B, ∃ e : StarCoordinates F x.key.G base,
      Nonempty (TemperedBlockLabels L basis x.key e)) →
    ∀ (jac : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)) (code : Function.Injective (TableOcc.code (B := B))),
    let X := tableSpectrum B L code jac
    (∀ (σ : TableOcc B) b d, 2 ≤ d → Odd ((σ.param L).count (b,d)) →
      X.power b d σ ((σ.param L).count (b,d)) = 0 →
      Nonempty (InitialBounded.Segment (starFamilySpectrum L code jac σ) b d)) →
    StarTableRestrictions X

end Langlands.Endoscopy.CoTempered
