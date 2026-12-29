import Langlands.Endoscopy.CoTempered.InitialIterated
import Langlands.Endoscopy.CoTempered.InitialOrdered
import Langlands.Endoscopy.CoTempered.InitialReconstruction
import Langlands.Endoscopy.CoTempered.InitialAction
import Langlands.LocalField.PadicBridge

/-! # A nested Jacquet flag and a suffix of zero exponents -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Packet Induction.BinaryTensor
open ECR ECR.NegativePacking GeneralLinear InitialLanglands InitialReconstruction
open InitialOrdered InitialZeroTail InitialAction AubertLevi Aubert.General MeasureTheory
open scoped Classical
universe t v k i g r o w l e h
set_option maxHeartbeats 4400000

namespace InitialWord
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {W : Type w} {Λ : Type l}
    {E : Type e} [Field E] [TopologicalSpace E] (S : StandardModules.{g,max g r,l} Λ)
    (J : TableJacquetData B E W)

/-- The comparison in stages for the packed segments. Only the actual
iterated induction occurs on the residual side of the last comparison. -/
structure Packed (q a t : TableIrr B) (b : W) (ρ : Λ) (n y : ℕ) (M : HalfMultisegment Λ)
    (P : SmoothRep.{0,g,max g r} ℂ (B.Y.group q.1).X) where
  gl : LocalGroup.{g}
  blocks : SmoothRep.{0,g,max g r} ℂ gl.X
  outer : ParabolicModel (B.Y.group q.1).X (gl.X × (B.Y.group a.1).X)
  packed : P.representation.Equiv (outer.ind
    (external blocks.representation ((B.Y.group a.1).model a.2).representation))
  join : Join S (B.Y.group q.1) a t ρ n y M gl blocks outer
  pairs : InitialSorting.Pairs S (B.Y.group q.1) (B.Y.group t.1) (S.opposite (augmented ρ n y M))
    ((B.Y.group t.1).model t.2)
  split : ∀ (R : S.Induced (B.Y.group q.1) (B.Y.group t.1) (S.opposite (augmented ρ n y M)))
    (u : List (HalfSegment Λ)), (u : Multiset (HalfSegment Λ)) = S.opposite (positive ρ y M) →
    List.ofFn R.seg = u ++ List.replicate n (point (S.dual ρ)) →
    ∃ (H : B.C.G) (L : S.Induced (B.Y.group q.1) (B.Y.group H) (S.opposite (positive ρ y M))),
      List.ofFn L.seg = u ∧ ∃ Y, InitialIterated.Stages J (J.seg b 1) t n H Y ∧
        Nonempty (Representation.Equiv (R.ind t.2) (InitialSorting.induced L Y))

/-- Parabolic and GL product models at the two ends of the word. The
induction comparison at the flag endpoint is needed only for the given label. -/
structure Models (D : TableJacquetData B E W) (q a : TableIrr B) (b : W) (ρ : Λ) (m y : ℕ) where
  F : Family.{g,max g r} (B.Y.group q.1)
  products : InitialTranspositions.Models F
  front : ∀ i t, Nontrivial (F 0 ((i+1,i+1) :: t)) →
    ∃ (M : HalfMultisegment Λ) (L : S.Induced (B.Y.group q.1) (B.Y.group a.1) (S.opposite M)) (u : List (HalfSegment Λ)),
      List.ofFn L.seg = ⟨S.dual ρ,-(2*(i : ℤ)+2),1⟩ :: u ∧
      Nonempty ((F 0 ((i+1,i+1) :: t)).representation.Equiv (L.ind a.2))
  Z : Layer q
  flag : InitialOrdered.Flag.{t,v,k,i,g,max g r,o,w,e,h} D q b m (m+y) Z
  limit : Jacquet.Localization.IsLimitOfCompactSubgroups Z.U
  stages : letI := LocalGroup.isNonarchimedean (B.Y.group q.1)
           ∀ τ, (⟨Z.H,τ⟩ : TableIrr B) = a → Nonempty
             (((normalizedInductionFunctor Z.split Z.closed).obj (Z.model τ)).representation.Equiv
               (F 0 (word (JacquetOccurrence.orders m y) (y+1))).representation)
  packed : (0 < y → 0 < m) → ∀ M (x : TableOcc B), Standard S a M x.code →
    InitialNested.Nested M → Nonempty (Packed S J q a x.code b ρ (m - if 0 < y then 1 else 0) y M
      (F (InitialPacking.endpoints m y) []))

end InitialWord

/-- Recover the word used for the Langlands data from actual Jacquet and
induction counts, with the original GL factor at exponent zero. -/
def InitialWordStatement : Prop :=
  StarCuspidalSliceStatement.{e,g,max (g+1) e r} → StarProductQuotientStatement.{e,g,max (g+1) e r} →
  StarTensorLabelsStatement.{t,v,k,i,g,max (g+1) e r,o,e} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max (g+1) e r,o} K}
    [∀ H, SecondCountableTopology (B.Y.group H).X] {W : Type w} {Λ : Type l}
    {p : ℕ} [Fact p.Prime] {E : PadicField.{e} p}
    [TopologicalSpace E.Carrier] [ValuativeRel E.Carrier] [IsNonarchimedeanLocalField E.Carrier]
    [ValuativeExtension (Padic p) E.Carrier] [IsModuleTopology (Padic p) E.Carrier]
    (S : StandardModules.{g,max (g+1) e r,l} Λ) (f : Λ → W)
    (J : TableJacquetData B E.Carrier W) (Q : InitialTower.System.{t,v,k,i,g,max (g+1) e r,o,w,e} J)
    (c : E.Carrier ≃+* E.Carrier) (hc : Continuous c) (hc' : Continuous c.symm)
    (att : W → ∀ n, SmoothRep.{0,e,max (g+1) e r} ℂ (GeneralLinear n E.Carrier) → Prop)
    (N : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)),
    let φ := fun b => dualAction (J.rank b) c hc hc'
    let D := reflected.{t,v,k,i,g,max e r,o,w,e} J φ
    (∀ ρ, f (S.dual (S.dual ρ)) = f ρ) → InitialTower.StandardLevi.{t,v,k,i,g,max (g+1) e r,o,l} B S →
    (∀ x : TableOcc B, x.key.G.degree < Q.cap → B.UnitaryMembers x.key) →
    J.SegAttached ({} : E.TopologicalData).toLocalFieldData att → D.Actual N →
    (∀ H (x : (B.Y.group H).X), Measure.modularCharacter x = 1) →
    ∀ (q a : TableIrr B) (b : W) (ρ : Λ) (m y : ℕ), f ρ = b → 0 < J.rank b →
      (B.index q.1).degree ≤ Q.cap →
      (∀ H R L, J.levi H (J.rank b) R = some L → L.InductionTopology ∧
        Jacquet.Localization.IsLimitOfCompactSubgroups L.U) →
      TableJacquetData.ActualInduction.{t,v,k,i,g,max (g+1) e r,o,w,e} J b 1 (Q.A b) →
      J.Reaches b q.1 (m+y) a.1 →
      InitialWord.Models.{t,v,k,i,g,max (g+1) e r,o,w,l,e,h} S J D q a b ρ m y →
      Nonempty (Word.{g,max (g+1) e r,i,o,w,t,v,k,l,e} S f N Q q a b m y)

end Langlands.Endoscopy.CoTempered
