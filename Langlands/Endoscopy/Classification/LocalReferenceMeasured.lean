import Langlands.Endoscopy.Classification.LocalReferenceMotions
import Langlands.Endoscopy.Classification.LocalAubertMatching

/-! Reuse the measured rows of the ordered cuts in the reference chart. -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Orbital
open Langlands.GroupScheme HarmonicAnalysis SimultaneousTransfer Packet PrincipalCuts
open LocalGroup.OrderedOrbits _root_.CategoryTheory
open scoped Classical PointInstances CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 2400000
universe u v w i g r o a t d

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]

theorem Datum.raw_adjust (m : Datum F) (c : ℂˣ)
    (δ : Regular (Iso.refl m.H)) (p : Regular m.X.α) :
    Transfer.rawFactor (m.adjust c).A δ p = (c : ℂ) * Transfer.rawFactor m.A δ p := by
  have mul : m.N.extend m.E (fun z => c * m.A.Δ z) δ p.val =
      (c : ℂ) * m.N.extend m.E m.A.Δ δ p.val := by
    unfold NormData.extend
    split <;> simp
  change m.N.twistRoot * m.N.extend m.E (fun z => c * m.A.Δ z) δ p.val *
      Transfer.deltaIV m.X.α m.E δ p = _
  rw [mul, mul_left_comm, mul_assoc]
  rfl

namespace Atlas.MeasuredRows
attribute [local instance high] LocalGroup.conjugation
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : A (B.P x).I} {U : Atlas F D}
    {Y : U.table.row.OrderedCuts x s} (M : U.MeasuredRows Y)

/-- Preserve the target lists, product measures and both transversals.
Undo the ordered factor correction in the source coefficients alone. -/
def originalOrbits (Y : U.table.row.OrderedCuts x s) :
    LocalGroup.OrderedOrbits (B.group x) (B.group (D.choice x s).pos.key)
      (B.group (D.choice x s).neg.key) where
  Regular := Y.groupOrbits.Regular
  source δ := (B.group x).scaleOrbits
    (B.tensorRatio (B.P x).group (D.choice x s).pos.factor.param.group
      (D.choice x s).neg.factor.param.group) (Y.groupOrbits.source δ)
  pos := Y.groupOrbits.pos
  neg := Y.groupOrbits.neg

def originalClasses : (originalOrbits Y).Classes (M.entry.m.localMatching M.central M.tori) where
  row := M.classes.row
  covers := M.classes.covers
  scale := M.classes.scale
  source := M.classes.source
  target := M.classes.target

theorem originalSource :
    M.originalClasses.SourceOrbits (fun z => (M.entry.point z).val * M.entry.rep) := by
  intro δ j
  obtain ⟨e,he,hw,ho⟩ := M.source δ j
  refine ⟨e,he,?_,ho⟩
  let c := B.orderedUnit (B.P x).group (D.choice x s).pos.factor.param.group
    (D.choice x s).neg.factor.param.group
  let p := (M.classes.source δ j).val
  change B.tensorRatio (B.P x).group (D.choice x s).pos.factor.param.group
    (D.choice x s).neg.factor.param.group *
    ((Y.groupOrbits.source (M.classes.row δ)).term j).weight =
      (M.classes.scale δ : ℂ) * Transfer.rawFactor M.entry.m.A δ.val p
  have w : ((Y.groupOrbits.source (M.classes.row δ)).term j).weight =
      (M.classes.scale δ : ℂ) * Transfer.rawFactor (M.entry.m.adjust c).A δ.val p := hw
  rw [w, ← B.orderedUnit_inv]
  change (c : ℂ)⁻¹ * _ = _
  refine (congrArg (fun z : ℂ => (c : ℂ)⁻¹ * ((M.classes.scale δ : ℂ) * z))
    (M.entry.m.raw_adjust c δ.val p)).trans ?_
  exact (congrArg (fun z : ℂ => (c : ℂ)⁻¹ * z)
    (mul_left_comm (M.classes.scale δ : ℂ) (c : ℂ) _)).trans (inv_mul_cancel_left₀ c.ne_zero _)

theorem originalTarget :
    M.originalClasses.ProductTarget (productPoints D x s M.entry) := M.diagonal

variable (cv : U.Covers (D.choice x s))

include cv in
private theorem sameEntry : cv.choose.ord = M.entry := by
  have h : U.ordered (orderedIndex D x s) = some cv.choose.ord := by
    exact (congrArg (fun A : Atlas F D => A.ordered (orderedIndex D x s))
      cv.choose_spec.symm).trans cv.choose.orderedAt
  exact Option.some.inj (h.symm.trans M.lookup)

def installed (cv : U.Covers (D.choice x s)) : Charts F D (D.choice x s) where
  atlas := U
  gl := cv.choose.gl
  ord := M.entry
  principalAt := (congrArg (fun A : Atlas F D => A.principal ⟨x,(D.gl x).principal⟩)
    cv.choose_spec.symm).trans cv.choose.principalAt
  orderedAt := M.lookup
  component := by
    rw [← M.sameEntry cv]
    exact cv.choose.component

/-- Supplement the ordered measurements by the discriminant normalization
and the two principal entries at their respective keys. -/
def reference (cv : U.Covers (D.choice x s))
    (scale : ∀ δ, (M.classes.scale δ : ℂ) =
      sqrtDiscriminant (Iso.refl M.entry.m.H) (M.entry.m.E.project δ.val.val))
    {T P N : TransferCoordinate.{t,t,d}} (coord : M.entry.m.AtCoordinate T)
    (pos : U.FactorEntry (D.choice x s).pos Y.groupOrbits.pos P)
    (neg : U.FactorEntry (D.choice x s).neg Y.groupOrbits.neg N) :
    (M.installed cv).ReferenceData.{u,v,w,i,g,r,o,a,t,d} where
  O := originalOrbits Y
  central := M.central
  tori := M.tori
  classes := M.originalClasses
  source := M.originalSource
  product := M.originalTarget
  scale := scale
  ambient := T
  coord := coord
  left := P
  right := N
  pos := pos
  neg := neg

open Transfers.OrderedCuts in
theorem charts_and_products (ep : B.TrivialEndpoint) (cv : U.Covers (D.choice x s))
    (scale : ∀ δ, (M.classes.scale δ : ℂ) =
      sqrtDiscriminant (Iso.refl M.entry.m.H) (M.entry.m.E.project δ.val.val))
    {T P N : TransferCoordinate.{t,t,d}} (coord : M.entry.m.AtCoordinate T)
    (pos : U.FactorEntry (D.choice x s).pos Y.groupOrbits.pos P)
    (neg : U.FactorEntry (D.choice x s).neg Y.groupOrbits.neg N)
    (motions : (M.reference cv scale coord pos neg).Motions) :
    (∃ (X : SourceSpace F) (V : StableSpace F) (q : LocalMatching X V)
      (C : Y.GroupChart q), ∀ i j, ∃ (p : Regular V.φ) (a : ℂ), ∀ t,
        Y.grid (pair t) i j = a * V.tests.orbital p (C.target t)) ∧
    ∃ Q : Transfers.ReferenceChart.{u,v,w,i,g,r,o,a,t,t,d} U.table.row x s, Q.ProductTests :=
  ⟨M.charts, motions.atRow ep rfl⟩

end Atlas.MeasuredRows
end Langlands.Endoscopy.Classification.PacketTable.Orbital
