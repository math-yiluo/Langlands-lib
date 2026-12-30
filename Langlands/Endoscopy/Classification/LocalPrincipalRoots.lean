import Langlands.Endoscopy.Classification.LocalPrincipalTrace
import Langlands.Analysis.Local.InvolutiveHaarCharacter
import Langlands.Representation.Aubert.GeneralLinearModulusCompatibilityProof
import Langlands.Representation.Aubert.General.Conjugation
import Langlands.Group.GL.CountabilityProof

noncomputable section
namespace Langlands.Endoscopy.Classification
open MeasureTheory SimultaneousTransfer TwistedAubert
open Aubert.General Aubert.ActualCutComplex
open scoped NNReal ENNReal
universe u v w i g r o a b d

namespace PrincipalCuts
variable {G : LocalGroup.{g}} {M : LocalGroup.{b}} {θ : MulAut G.X} {τ : MulAut M.X}
  (P : Descent G θ M τ)

private theorem Descent.ad_val (m : M.X) (u : P.chart.U) :
    (P.chart.adU m u).val = P.chart.i m * θ u.val * (P.chart.i m)⁻¹ := by
  rw [P.chart.restrict, P.inclusion]
  apply mul_right_cancel (b := P.chart.i m)
  rw [inv_mul_cancel_right]
  exact ((TwistedSpace.ofAut θ).chart (P.chart.i m)).apply_symm_apply
    ((TwistedSpace.ofAut θ).right (P.chart.i m) u.val)

private theorem Descent.ad_one (h : Function.Involutive θ) :
    letI := P.chart.closed.locallyCompactSpace
    mulEquivHaarChar (P.chart.adU 1) = 1 := by
  let := P.chart.closed.locallyCompactSpace
  apply RankinSelberg.TwoBlockFirstBlockLaurent.mulEquivHaarChar_eq_one_of_involutive
  intro x
  apply Subtype.ext
  simp only [P.ad_val, map_one, one_mul, inv_one, mul_one, h x.val]

private theorem Descent.root_sq [SecondCountableTopology G.X] (m : M.X) :
    letI := P.chart.closed.locallyCompactSpace
    mulEquivHaarChar (P.chart.adU m) = P.chart.root m ^ 2 := by
  let := P.chart.closed.locallyCompactSpace
  let : SecondCountableTopology P.chart.U :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : TopologicalSpace.MetrizableSpace P.chart.U :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable _
  let : P.chart.du.IsHaarMeasure := P.chart.haarU
  have e := mulEquivHaarChar_smul_map P.chart.du (P.chart.adU m)
  have hp := (P.chart.positive m).ne'
  have hmap : P.chart.du.map (P.chart.adU m) =
      ((P.chart.root m ^ 2)⁻¹ : ℝ≥0) • P.chart.du := by
    rw [P.chart.modulus, ← Measure.coe_nnreal_smul, ENNReal.coe_inv (pow_ne_zero _ hp),
      ENNReal.coe_pow]
  rw [hmap, smul_smul] at e
  apply (mul_inv_eq_one₀ (pow_ne_zero _ hp)).mp
  let t := mulEquivHaarChar (P.chart.adU m) * (P.chart.root m ^ 2)⁻¹
  calc
    t = Measure.haarScalarFactor (t • P.chart.du) P.chart.du := by
      rw [Measure.haarScalarFactor_smul, Measure.haarScalarFactor_self, smul_eq_mul, mul_one]
    _ = 1 := by
      have he : t • P.chart.du = P.chart.du := e
      simp only [he, Measure.haarScalarFactor_self]

/-- Transport the chart root to the positive half modulus of the corresponding
Levi element in the chosen group coordinates. -/
theorem Descent.root_eq [SecondCountableTopology G.X] (h : Function.Involutive θ)
    {X : Type v} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [LocallyCompactSpace X] (e : X ≃ₜ* G.X)
    {U L : Subgroup X} (hc : IsClosed (U : Set X)) (hn : L ≤ Subgroup.normalizer (U : Set X))
    (hu : ∀ u, e u ∈ P.chart.U ↔ u ∈ U) (m : M.X) (l : L) (hm : P.chart.i m = e l) :
    (P.chart.root m : ℂ) = (HaarModulus.closedHalfCharacter U hc L hn l : ℂˣ) := by
  let := P.chart.closed.locallyCompactSpace
  let := hc.locallyCompactSpace
  let : MeasurableSpace U := borel U
  let : BorelSpace U := ⟨rfl⟩
  let f : U ≃ₜ* P.chart.U :=
    { toFun := fun u => ⟨e u, (hu _).mpr u.property⟩
      invFun := fun u => ⟨e.symm u, (hu _).mp (by simp)⟩
      left_inv := fun u => Subtype.ext (e.symm_apply_apply u)
      right_inv := fun u => Subtype.ext (e.apply_symm_apply u)
      map_mul' := fun u v => Subtype.ext (e.map_mul u v)
      continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  let c := HaarModulus.normalizerConj U (Subgroup.inclusion hn l)
  have he : P.chart.adU m = (P.chart.adU 1).trans ((f.symm.trans c).trans f.symm.symm) := by
    ext x
    change (P.chart.adU m x).val = e (l.val * e.symm (P.chart.adU 1 x).val * l.val⁻¹)
    rw [map_mul, map_mul, map_inv, e.apply_symm_apply, P.ad_val, P.ad_val, hm, map_one,
      inv_one, one_mul, mul_one]
  have hs := P.root_sq m
  rw [he, mulEquivHaarChar_trans, P.ad_one h, one_mul, mulEquivHaarChar_trans_symm] at hs
  change (P.chart.root m : ℂ) = ((NNReal.sqrt (mulEquivHaarChar c) : ℝ) : ℂ)
  rw [hs, NNReal.sqrt_sq]

theorem Ordinary.Constant.root_eq {L : LocalGroup.{g}} [SecondCountableTopology (connected L).X]
    {O : Ordinary.{g,r} L} (C : O.Constant) (m : O.M) :
    (C.data.chart.root m : ℂ) =
      (HaarModulus.closedHalfCharacter O.U O.closed O.M O.h.levi_le_normalizer m : ℂˣ) := by
  exact C.data.root_eq (fun _ => rfl) (ContinuousMulEquiv.refl (connected L).X)
    O.closed O.h.levi_le_normalizer (fun u => by rw [C.radical]; rfl) m m (C.diagonal m)

end PrincipalCuts

namespace PacketTable.GLComparison
open PrincipalCuts
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {z : B.Swap x} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} {Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D z H}

theorem CutLevi.countable {s : Cuts x.G.degree} (P : Y.CutLevi s) :
    SecondCountableTopology P.M.X := by
  let := H.topology
  let S := Aubert.ActualCutComplex.shape s
  have : ∀ j : Fin S.length, SecondCountableTopology (Langlands.GeneralLinear (S.size j) E.Carrier) :=
    fun j => H.generalLinearSecondCountableTopology (S.size j)
  have : SecondCountableTopology (S.Levi E.Carrier) := inferInstance
  exact P.e.toHomeomorph.secondCountableTopology

theorem target_countable (Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D z H) :
    SecondCountableTopology (D.gl x).glGroup.X := by
  let := H.topology
  let := H.generalLinearSecondCountableTopology x.G.degree
  exact Y.target.symm.toHomeomorph.secondCountableTopology

set_option maxHeartbeats 800000 in
theorem CutLevi.root_eq {s : Cuts x.G.degree} (P : Y.CutLevi s)
    (h : Function.Involutive (D.gl x).twist) (m : P.M.X) :
    (P.data.chart.root m : ℂ) =
      (H.leviHalfModulus (Aubert.ActualCutComplex.shape s) (P.e m) : ℂˣ) := by
  let := H.topology
  let := H.valuativeRel
  let := H.localField
  let := H.fieldT2
  let := H.generalLinearLocallyCompactSpace x.G.degree
  let := H.generalLinearNonarchimedean x.G.degree
  let := Y.target_countable
  let S := Aubert.ActualCutComplex.shape s
  have hr := P.data.root_eq h Y.target (S.isClosed_unipotentSubgroup E.Carrier)
    S.generalSemidirectDecomposition.levi_le_normalizer P.radical m
    (S.leviEquiv E.Carrier (P.e m)) (P.diagonal m)
  rw [hr]
  unfold HaarModulus.closedHalfCharacter
  rw [S.generalLeviModulus_eq (H.leviModulus S) (Parabolic.generalLinearModulusCompatibility E H S)]
  simp only [Jacquet.complexCharacter, Jacquet.positiveHalfCharacter, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
  rfl

/-- The ordinary and twisted chart roots have the normalizations used in the trace formulas. -/
theorem PrincipalData.traceCharts (A : Y.PrincipalData)
    [SecondCountableTopology (connected (B.group x)).X] (h : Function.Involutive (D.gl x).twist)
    (hu : ∀ q ∈ standard x.G, letI := (A.ordinary q).na
      IsUnimodularModulus (A.ordinary q).U (A.ordinary q).closed) : A.TraceCharts :=
  ⟨inferInstance, Y.target_countable, fun s hs => (A.cut s hs).countable, h, hu,
    fun q _ => (A.descent q).root_eq, fun s hs => (A.cut s hs).root_eq h⟩

end PacketTable.GLComparison
end Langlands.Endoscopy.Classification
