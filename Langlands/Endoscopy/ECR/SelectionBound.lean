import Langlands.Endoscopy.ECR.TraceBound
import Langlands.Endoscopy.ECR.SeriesSelection
import Langlands.Endoscopy.ECR.SelectionTransport

/-! # Simultaneous selection of ordinary classes and twisted traces -/

noncomputable section
namespace Langlands.Endoscopy.ECR.TwistedExtension
open OrdinarySelection MeasureTheory BaseChange HarmonicAnalysis
open SmoothRep.IrreducibleGrothendieckProof SmoothRep.FiniteLengthGrothendieckGroup
open scoped Classical
universe a b u r
variable {H : Type a} {K : Type b} [Group H] [Group K]
    [TopologicalSpace H] [TopologicalSpace K] {α : MulAut H} {β : MulAut K}
    [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
    [IsTopologicalGroup K] [T2Space K] [LocallyCompactSpace K] [TotallyDisconnectedSpace K]
    {R : Type r} [AddCommGroup R] [Module ℂ R] {τ : Representation ℂ H R}
    {A : TwistedExtension α τ} {ha : IsAdmissible τ} {hi : τ.IsIrreducible}
    [MeasurableSpace K] [BorelSpace K] [MeasurableSpace (H × K)] [BorelSpace (H × K)]
    {ν : Measure (H × K)} [ν.IsHaarMeasure] {μ : Measure K}
    [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
    (L : Selector.{a,b,u,u,u,r} β ν μ A ha hi)

/-- The fixed middle factor with the involution transported from the multiplicity space. -/
def Fixed.selected (A : TwistedExtension α τ) (ha : IsAdmissible τ) (hi : τ.IsIrreducible)
    (X : Fixed.{max a b,u} (MulEquiv.prodCongr α β)) (j : τ.Equiv X.piece.σ) : Fixed.{b,u} β :=
  ⟨SmoothRep.of X.model.π X.model.admRight.1,X.model.admRight,X.model.simpleRight,
    (X.piece.T.middle A).transport (MiddleIdentification.equiv (X.piece.reindex j) ha hi).symm⟩

theorem Fixed.eval_selected (X : Fixed.{max a b,u} (MulEquiv.prodCongr α β))
    (j : τ.Equiv X.piece.σ) :
    L.eval (X.piece.total ν X.adm) = (X.selected A ha hi j).trace μ := by
  rw [L.apply_total X.piece X.adm X.simple]
  let e := (MiddleIdentification.equiv (X.piece.reindex j) ha hi).symm
  let U := X.piece.T.middle A
  have he (v) : e (U.op v) = (1 : ℂ) • (U.transport e).op (e v) := by
    rw [one_smul]
    change _ = e (U.op (e.symm (e v)))
    rw [e.symm_apply_apply]
  have hc := U.trace_scale (U.transport e) e μ (X.piece.admissible ha hi) X.model.admRight he
  rw [one_smul] at hc
  exact hc

namespace TraceBound
private theorem on_fixed (Y : Simple.{max a b,u} (H × K))
    (T : TwistedExtension (MulEquiv.prodCongr α β) Y.obj.representation) :
    TraceBound β μ (project τ K (simpleClass Y))
      (L.eval (twistedDistribution ν Y.obj.representation Y.property.2 T.op.toLinearMap)) := by
  let X : Fixed.{max a b,u} (MulEquiv.prodCongr α β) := ⟨Y.obj,Y.property.2,Y.property.1,T⟩
  let Z : Simple.{b,u} K := ⟨SmoothRep.of X.model.π X.model.admRight.1,
    X.model.simpleRight,X.model.admRight⟩
  have hp : project τ K (simpleClass Y) =
      if Nonempty (τ.Equiv X.piece.σ) then simpleClass Z else 0 :=
    project_tensor τ (A := Y.obj) (B := Z.obj) (σ := X.model.σ) X.model.equiv ha hi
      Y.property.1 _ X.model.simpleLeft Z.property.1 _
  change TraceBound β μ _ (L.eval (X.piece.total ν X.adm))
  rw [hp]
  split
  next h =>
    rw [X.eval_selected L h.some]
    exact .fixed Z (X.selected A ha hi h.some).twist
  next h =>
    rw [L.apply_total X.piece X.adm X.simple,X.piece.character_zero μ A ha hi h]
    exact .zero

/-- Select the same outer type on both sides of a bound. -/
theorem select {c : SmoothRep.FiniteLengthGrothendieckGroup.{0,max a b,u} ℂ (H × K)}
    {f : Distribution (H × K)} (h : TraceBound (MulEquiv.prodCongr α β) ν c f) :
    TraceBound β μ (project τ K c) (L.eval f) := by
  induction h with
  | zero => rw [map_zero,map_zero]; exact .zero
  | silent Y =>
    obtain ⟨X,Z,⟨e⟩⟩ := factor Y
    have he : simpleClass Y = simpleClass (pair X Z) := ofRepresentation_eq_of_equiv _ _ e
    rw [map_zero,he,project_pair τ ha hi]
    split
    · exact .silent Z
    · exact .zero
  | fixed Y T => exact on_fixed L Y T
  | add _ _ ih ik => rw [map_add,map_add]; exact ih.add ik

end TraceBound
end Langlands.Endoscopy.ECR.TwistedExtension
