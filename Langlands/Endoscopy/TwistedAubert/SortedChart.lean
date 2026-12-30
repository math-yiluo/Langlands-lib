import Langlands.Endoscopy.TwistedAubert.RowSupport
import Langlands.Endoscopy.TwistedAubert.ColumnPullback

/-! # The sorted chart on an induced whole support grade -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 120000
namespace Langlands.Endoscopy.TwistedAubert.GLComplex.Columns
open GeneralLinear Geometric NormalizedIntertwining Aubert.ActualCutComplex
universe u v
variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} {n : ℕ}
variable {T : E.TopologicalData}
variable {Y : GLComplex.{u,v} T n} (L : Y.Columns) {s : Cuts n}
    (O : SupportOrder T L.shape (Aubert.ActualCutComplex.shape s)) (i : Fin O.length)
    (x : RowAssignment L.shape (Aubert.ActualCutComplex.shape s)) (hx : x.cell.val = O.index i) (D : x.OrbitData T)
local notation "C" => Aubert.ActualCutComplex.shape s

/-- The actual grade in the original Jacquet module, expressed in the
refined induction model on the row Levi. -/
def rowChart :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    ((L.support O).gradedRepresentation i).ρ.Equiv
      (T.normalizedRefinedInduced C D.R
        (x.coefficient T D.S D.R D.source.2.1 D.target.2.1 L.source).representation) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  exact (Representation.equivOfIso (L.supportGradedIso O i).symm).trans
    (x.supportEquiv O i hx D L.source)

/-- The induced support grade as the normalized product in stable sorted order. -/
def sortedChart :
    letI := T.topology
    (GLComplex.piece (L.support O) i).ρ.Equiv
      (NormalizedIntertwining.induced T (permutedShape L.shape x.order)
        (permutedBlocks (B := L.shape) (T := T) x.order (fun j => (L.A j).obj)) 0).representation := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let e := T.normalizedParabolicInducedEquiv C (L.rowChart O i x hx D)
  let e' := RowAssignment.geometricInduction.{u,v} T x D.S D.R D.source.2.1 D.target.2.1
    (fun j => (L.A j).obj)
  exact e.trans e'

private theorem composite {G V W U : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup U] [Module ℂ U]
    {ρ : Representation ℂ G V} {τ : Representation ℂ G W} {υ : Representation ℂ G U}
    (a : ρ.Equiv τ) (b : τ.Equiv υ) (f : V) :
    (a.trans b).toLinearEquiv f = b.toLinearEquiv (a.toLinearEquiv f) := rfl

theorem sortedChart_apply :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    ∀ f : GLComplex.piece (L.support O) i,
      (L.sortedChart O i x hx D).toLinearEquiv f =
        (RowAssignment.geometricInduction.{u,v} T x D.S D.R D.source.2.1 D.target.2.1
          (fun j => (L.A j).obj)).toLinearEquiv
          ((T.normalizedParabolicInducedEquiv C (L.rowChart O i x hx D)).toLinearEquiv f) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro f
  let e := T.normalizedParabolicInducedEquiv C (L.rowChart O i x hx D)
  let e' := RowAssignment.geometricInduction.{u,v} T x D.S D.R D.source.2.1 D.target.2.1
    (fun j => (L.A j).obj)
  have h := composite e e' f
  exact h

/-- The value of an induced section uses the original grade at the same
ambient point, followed by row evaluation at the identity. -/
theorem sortedChart_eval :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI := T.leviTopologicalGroup C
    ∀ (f : GLComplex.piece (L.support O) i) (g : GeneralLinear n E.Carrier),
    inducedEval (T := T) (B := permutedShape L.shape x.order)
      (π := permutedBlocks (B := L.shape) (T := T) x.order (fun j => (L.A j).obj)) (s := 0)
      ((L.sortedChart O i x hx D).toLinearEquiv f) g =
      PiTensorProduct.reindex ℂ (fun j => ((L.A j).obj : Type (max u v))) x.order
        ((CuspidalSupport.fullRefinedJacquetEquiv T L.shape D.S (x.source_full D.S D.source.2.1)
          (blockTensorRepresentation T L.shape (fun j => (L.A j).obj))).toLinearEquiv
            (((L.rowChart O i x hx D).toLinearEquiv (f.val.val g)).val.val (1 : (C).Levi E.Carrier))) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.leviTopologicalGroup C
  intro f g
  let e := T.normalizedParabolicInducedEquiv C (L.rowChart O i x hx D)
  have h := RowAssignment.geometricInduction_eval.{u,v} T x D.S D.R D.source.2.1 D.target.2.1
    (fun j => (L.A j).obj) (e.toLinearEquiv f) g
  rw [L.sortedChart_apply O i x hx D f]
  refine h.trans ?_
  rfl

/-- Project a supported inducing section to the grade of the original module. -/
abbrev supportClass :
    letI := T.topology
    ((parabolicInductionSupportFiltration.{u,max u v} T L.shape C O.cells).step i.succ).representation
      L.source → (L.support O).gradedRepresentation i :=
  letI := T.topology
  fun f => (L.supportGradedIso O i).hom.hom (parabolicJacquetSupportClass T L.shape C O.cells i
    L.source f)

theorem supportClass_surjective : letI := T.topology
    Function.Surjective (L.supportClass O i) := by
  let := T.topology
  let e := Representation.equivOfIso (L.supportGradedIso O i)
  exact e.surjective.comp (parabolicJacquetSupportClass_surjective T L.shape C O.cells i L.source)

/-- At every row Levi point this is the integral of the actual orbit restriction. -/
theorem rowChart_eval :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI := T.leviTopologicalGroup C
    let t := parabolicInductionSupportFiltration.{u,max u v} T L.shape C O.cells
    ∀ f : (t.step i.succ).representation L.source,
    ∃ g : Induction.CompactFunctions (parabolicOrbitStabilizer E.Carrier L.shape C x.cell.val.val)
      (parabolicOrbitCoefficient E.Carrier L.shape C x.cell.val.val (T.leviHalfModulus L.shape)
        L.source.representation),
      (∀ q : (C).parabolic E.Carrier, Induction.eval _ _ g.val q =
        Induction.eval (L.shape.parabolic E.Carrier)
          (L.shape.inducingRepresentation (T.leviHalfCharacter L.shape) L.source.representation)
          f.val ((permutation n E.Carrier x.cell.val.val)⁻¹ * q.val)) ∧
      ∀ l : (C).Levi E.Carrier,
        (CuspidalSupport.fullRefinedJacquetEquiv T L.shape D.S (x.source_full D.S D.source.2.1)
          L.source.representation).toLinearEquiv
            (((L.rowChart O i x hx D).toLinearEquiv (L.supportClass O i f)).val.val l) =
          x.orbitValue D L.source g l := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.leviTopologicalGroup C
  intro t f
  have he : (L.rowChart O i x hx D).toLinearEquiv (L.supportClass O i f) =
      (x.supportEquiv O i hx D L.source).toLinearEquiv (parabolicJacquetSupportClass T L.shape C O.cells i
        L.source f) := by
    let e := Representation.equivOfIso (L.supportGradedIso O i)
    exact congrArg (x.supportEquiv O i hx D L.source).toLinearEquiv (e.toLinearEquiv.symm_apply_apply _)
  rw [he]
  exact x.supportEquiv_eval O i hx D L.source f

end Langlands.Endoscopy.TwistedAubert.GLComplex.Columns
