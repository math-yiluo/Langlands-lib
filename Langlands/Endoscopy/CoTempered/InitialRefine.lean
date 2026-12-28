import Langlands.Endoscopy.CoTempered.InitialFlag
import Langlands.Endoscopy.CoTempered.InitialCoordinate

/-! # One Jacquet refinement with a fixed earlier tensor factor -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification GeneralLinear SmoothRep InitialFlag InitialPrefix
open StarTableQuotient InitialFiber
open _root_.CategoryTheory
open scoped Classical
universe t v k i g r o w u h
set_option maxHeartbeats 2600000

/-- Exactness and the comparisons with the residual Jacquet module and the
fixed tensor models suffice for a step of the ordered flag. -/
def InitialRefineStatement : Prop :=
  StarCuspidalSliceStatement.{u,g,r} → StarProductQuotientStatement.{u,g,r} →
  StarTensorLabelsStatement.{t,v,k,i,g,r,o,u} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {E : Type u} [Field E] (T : LocalFieldData E),
    letI := T.topology
    ∀ {W : Type w} (D : TableJacquetData B E W) (N : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)),
    D.Actual N → ∀ (b : W) (d : ℕ), 0 < D.rank b → (D.seg b d).IsIrreducible →
    IsSupercuspidal (D.seg b d).representation →
    ∀ (A Z : Stage B) [IsTopologicalGroup Z.M] [T2Space Z.M] [TotallyDisconnectedSpace Z.M]
      (L : TableLevi B E A.H Z.H (D.rank b)), D.levi A.H (D.rank b) Z.H = some L →
    ∀ (F : SmoothRep.{0,g,r} ℂ A.M ⥤ SmoothRep.{0,g,r} ℂ Z.M),
    PreservesFiniteLength F → PreservesFiniteLengthShortExact F →
    (Z.X.val ≅ F.obj A.X.val) → Z.X.val.IsAdmissible →
    ∀ {G : Type h} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
      (e : Z.M ≃ₜ* G × L.M) (ξ : SmoothRep.{0,h,r} ℂ G), ξ.IsAdmissible → ξ.IsIrreducible →
    ∀ (H : LocalGroup.{g}) (f : Z.M ≃ₜ* GeneralLinear (D.rank b) E × H.X),
    (∀ a, e (f.symm (a,1)) = (1,L.equiv.symm (a,1))) →
    (∀ π : B.S.Irr A.H, let J := jacquet L ((B.Y.group A.H).model π)
      J.HasFiniteLength ∧ J.IsAdmissible ∧ Nonempty (F.obj (A.model π) ≅ (pack e ξ).obj J)) →
    (∀ τ : B.S.Irr Z.H, Nonempty (Z.model τ ≅ (pack e ξ).obj (datum L (D.seg b d) τ))) →
      Nonempty (Step D b (N b d) A Z)

end Langlands.Endoscopy.CoTempered
