import Langlands.Endoscopy.Classification.LocalAubertRows
import Langlands.Endoscopy.Classification.LocalAubertFamily
import Langlands.Endoscopy.CoTempered.ArthurRow
import Langlands.Endoscopy.CoTempered.MixedChartedKeys
import Langlands.Endoscopy.CoTempered.MixedAssemblyProof

/-! # The GL comparison in common rational charts -/

set_option autoImplicit false
noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Parameter Parameter.LocalKind CoTempered TwistedAubert PrincipalCuts PrincipalCuts.Rational
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme
open SimultaneousTransfer HarmonicAnalysis TraceFormula
open scoped Langlands.Endoscopy.SimultaneousTransfer.PointInstances _root_.CategoryTheory.MonObj
open scoped Classical
universe u v w i g r o a b d t l n

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : B.Swap x} {p : ℕ} [Fact p.Prime]

/-- A GL comparison with specified change of coordinates and terminal sign. -/
structure MeasuredComparison (D : B.Transfers.{u,v,w,i,g,r,o,a}) (s : B.Swap x)
    {L : PadicField.{b} p} (H : L.TopologicalData)
    (e : (D.gl x).glGroup.X ≃ₜ* (D.gl s.original).glGroup.X) (β : ℂ) where
  Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D s H
  change : Y.transport.changeGL = e
  haar : Y.transport.SameHaar
  matching : Y.SameMatching
  detects : Y.Detects β

variable {L₀ : Type l} [Field L₀] [ValuativeRel L₀] [TopologicalSpace L₀]
    [IsNonarchimedeanLocalField L₀] [CharZero L₀]
    {G T : GroupScheme (Spec (CommRingCat.of L₀))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    [IsAffine T.X.left] [LocallyOfFiniteType T.X.hom] [IsAffineHom T.X.hom]
    {α : G ≅ G} {Q : Source α} {E₀ : Auxiliary (Iso.refl T) (Iso.refl T)} {S : Stable E₀}
    {N : NormData α (Iso.refl T)} {M : MatchingData N Q S}
    [SecondCountableTopology (D.gl s.original).glGroup.X]
    [SecondCountableTopology (PrincipalCuts.connected (B.group s.original)).X]
    [SecondCountableTopology (D.gl x).glGroup.X]
    [SecondCountableTopology (PrincipalCuts.connected (B.group x)).X]

theorem GLComparison.measured_of_matchingData {L : PadicField.{b} p} {H : L.TopologicalData}
    (Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D s H)
    (C : OrbitChart (Rational.group Q.dg) (D.gl x).glGroup (rationalPoints.mapEquiv α) (D.gl x).twist)
    (J : OrbitChart (Rational.group S.dg) (PrincipalCuts.connected (B.group x)) 1 1)
    (C₀ : OrbitChart (Rational.group Q.dg) (D.gl s.original).glGroup
      (rationalPoints.mapEquiv α) (D.gl s.original).twist)
    (J₀ : OrbitChart (Rational.group S.dg) (PrincipalCuts.connected (B.group s.original)) 1 1)
    (ha : ∀ z, Y.transport.changeGL (C.e z) = C₀.e z)
    (hb : ∀ z, connectedMap (B := B) s.packetGroup_eq.symm (J.e z) = J₀.e z)
    (hm : D.UsesMatchingData x M C J) (hm₀ : D.UsesMatchingData s.original M C₀ J₀) :
    Y.transport.SameHaar ∧ Y.SameMatching := by
  have hH := Y.transport.sameHaar (C.calibrated C₀ Y.transport.changeGL ha)
  exact ⟨hH, Y.matching_of_rows (Transfers.presents_rationalRows M C J hm)
    (Transfers.presents_fixed M C₀ J₀ hm₀) (Y.covers_rationalRows M C J C₀ J₀ ha hb) hH⟩

private theorem connectedMap_back {A A' : B.C.G} (e : A = A')
    (z : (PrincipalCuts.connected (B.Y.group A)).X) :
    connectedMap (B := B) e.symm (connectedMap (B := B) e z) = z := by
  cases e
  rfl

variable {F : PadicField.{b} p} {E : Extension F}
    (R : MixedOperators.RowContext.{b,t,d} F E) {k : ℕ} {m : Fin k → ℕ}
    {A : ∀ j, ARep nonarchimedean (weilSubgroup F E) (m j)}
    (Z : MixedKeyRows.ChartedKeys R.σ R.square R.ψ R.c D A s.original x s.packetGroup_eq M)

set_option maxHeartbeats 1800000 in
/-- The same coordinates on rational points give both the sign comparison and
the transport of matching functions from the swapped to the original key. -/
theorem Swap.measured_of_charts (weyl : ColumnWeylStatement.{b,d,b})
    {δ : ℂ} (hp : ∀ j, R.Parity (A j) δ) (ht : ∀ j, TemperedA (A j))
    (hm : ∀ j, 0 < m j) (hn : ∑ j, m j = x.G.degree) (pos : 0 < x.G.degree) :
    Nonempty (MeasuredComparison.{u,v,w,i,g,r,o,a,b,d} D s (fieldData F E) Z.change
      (MixedCross.sign R.lift A)) := by
  have hd : 0 < ∑ j, m j := hn.symm ▸ pos
  obtain ⟨src⟩ := R.existsRow arthurRow hp hd
  obtain ⟨tgt⟩ := R.existsRow arthurRow (X := fun j => swapRep (A j))
    (ε := δ) (fun j => MixedOperators.swap_parity R.lift (A j) (hp j)) hd
  obtain ⟨I, hi⟩ := Z.src src
  obtain ⟨J, hj⟩ := Z.tgt tgt
  obtain ⟨Y, hY, hβ⟩ := s.comparison_of_rows R (src := src) (tgt := tgt) I J weyl hp ht hm hn
  have ha : ∀ z, Y.transport.changeGL (Z.C'.e z) = Z.C.e z := by
    intro z
    let := (fieldData F E).topology
    rw [hY, ← hj z, ← hi z]
    change I.group (J.group.symm (J.group (Z.coord z))) = I.group (Z.coord z)
    rw [ContinuousMulEquiv.symm_apply_apply]
  have hb : ∀ z, connectedMap (B := B) s.packetGroup_eq.symm (Z.J'.e z) = Z.J.e z := by
    intro z
    rw [← Z.connects z]
    exact connectedMap_back (B := B) s.packetGroup_eq _
  obtain ⟨hH,hM⟩ := Y.measured_of_matchingData Z.C' Z.J' Z.C Z.J ha hb Z.uses' Z.uses
  refine ⟨Y, ?_, hH, hM, hβ⟩
  refine ContinuousMulEquiv.ext fun w => ?_
  obtain ⟨z,rfl⟩ := Z.C'.e.surjective w
  rw [ha z]
  change _ = Z.C.e (Z.C'.e.symm (Z.C'.e z))
  rw [ContinuousMulEquiv.symm_apply_apply]

set_option maxHeartbeats 2000000 in
/-- At positive degree the original tempered representative gives the packet
sign on the very comparison that transports principal matching. -/
theorem Swap.measured_parameter {P : StarPlace.{b,u} W} (U : StarFieldModels P B)
    {I : InfinitesimalData.{u,v,w,n} B.C}
    (ctx : MixedOperators.RowContext.{b,t,d} P.F P.E)
    (charts : MixedKeyRows.ChartedKeys ctx.σ ctx.square ctx.ψ ctx.c D
      (U.parameterFamily s) s.original x s.packetGroup_eq M)
    (weyl : ColumnWeylStatement.{b,d,b}) (pos : 0 < x.G.degree)
    (he : K = none ↔ P.lift = none) (hl : ctx.lift = P.lift)
    (hp : B.Presents x) (weights : MixedAllWeights.Comparison U I) :
    Nonempty (MeasuredComparison.{u,v,w,i,g,r,o,a,b,d} D s (fieldData P.F P.E)
      charts.change (I.beta (B.P x).blocks)) := by
  have parity : ∀ j, ctx.Parity (U.parameterFamily s j) x.G.blockSign := by
    intro j
    have h := U.parameterRep_parity s.original pos he
    unfold MixedOperators.RowContext.Parity
    rw [hl]
    cases hL : P.lift <;> rw [hL] at h <;> exact h
  rw [← U.parameterFamily_sign s hp weights, ← hl]
  exact Swap.measured_of_charts ctx charts weyl parity (U.parameterFamily_tempered s)
    (fun _ => pos) (Fintype.sum_unique _) pos

end Langlands.Endoscopy.Classification.PacketTable
