import Langlands.Endoscopy.Classification.ResidualLeviOrbits
import Langlands.Endoscopy.Classification.PrincipalCycle
import Langlands.Representation.Twist.AdmissibilityProof

/-! # Positive principal trace from orbital matching on the product Levi -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open HarmonicAnalysis Packet Packet.BlockProjection SimultaneousTransfer CoTempered.OrderedResidual
open scoped Classical
universe u v w i g r o a l

/-- The detecting rows on the first group may depend on the row on the
second group, as when requiring joint regularity. -/
theorem Detected.tensor_eq {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] {J : Type*} {I : J → Type*}
    {A : ∀ j, I j → Distribution X} {B : J → Distribution Y}
    {θ : Distribution X} {φ : Distribution Y} (ha : ∀ j, Detected (A j) θ) (hb : Detected B φ)
    {f h : SchwartzBruhat (X × Y)}
    (he : ∀ j k, Distribution.tensor (A j k) (B j) f = Distribution.tensor (A j k) (B j) h) :
    Distribution.tensor θ φ f = Distribution.tensor θ φ h := by
  rw [← sub_eq_zero, ← map_sub, Distribution.tensor_fubini]
  apply hb
  intro j
  rw [← Distribution.tensor_fubini, Distribution.tensor_apply]
  apply ha j
  intro k
  rw [← Distribution.tensor_apply, map_sub, he, sub_self]

namespace ProperInduction.MatrixChart
open Transfers
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}
    {p : B.ProperInduction x} {T : B.GeneralLinear}
    {P : ParabolicModel (B.group x).X (p.Levi T)}
    [NonarchimedeanGroup (B.group x).X]
    [∀ j, SecondCountableTopology (T.group (B.C.dim (p.gl j))).X]
    (C : p.MatrixChart.{u,v,w,i,g,r,o,l} T P)
    (D : B.Transfers.{u,v,w,i,g,max g r,o,a}) (s : A (B.P p.residual).I)

attribute [local instance] haar

abbrev outside : LocalGroup.{g} where
  X := p.GLProduct T
  haar := C.dg
  identity := ⊤

abbrev upperSide := (D.choice x (pad p.keep s)).pos
abbrev lowerSide := (D.choice p.residual s).pos

abbrev positiveRep := twist (C.gl.detTwist (upperSide D s).factor.eta) (p.glModel T)

omit [∀ j, SecondCountableTopology (T.group (B.C.dim (p.gl j))).X] in
theorem positive_admissible : IsAdmissible (C.positiveRep D s) := by
  let a := (upperSide D s).factor
  let χ := C.gl.detTwist a.eta
  have ho : IsOpen (χ.ker : Set (p.GLProduct T)) := by
    have h : (χ.ker : Set (p.GLProduct T)) = (fun z => (χ z : ℂ)) ⁻¹' {1} := by
      ext z
      exact ⟨fun e => congrArg (fun k : ℂˣ => (k : ℂ)) (show χ z = 1 from e),
        fun e => Units.ext (show (χ z : ℂ) = 1 from e)⟩
    rw [h]
    exact (C.gl.smooth a.eta a.isCharacter).isOpen_fiber 1
  exact (isAdmissible_twist_iff χ _ ho).mpr (p.glModel_admissible T)

abbrev positiveChar := Character.distribution C.dg (C.positiveRep D s) (C.positive_admissible D s)

theorem positive_weight (u : C.data.Test) :
    C.positiveChar D s (C.gl.tests C.theta u) =
      PrincipalFactors.weight D C.data x (pad p.keep s) u := by
  let a := (upperSide D s).factor
  exact Character.distribution_twist_weightedTest C.dg (p.glModel T) (p.glModel_admissible T)
    (C.gl.detTwist a.eta) (C.gl.smooth a.eta a.isCharacter) (C.positive_admissible D s) _

variable {C D s} (F : D.PrincipalFactors C.data x p.residual (pad p.keep s) s)
    [∀ z, SecondCountableTopology (D.gl z).glGroup.X]

/-- A twisted Levi presentation of the principal data on the positive side.
The comparison of the two expansions is on product orbital values. -/
structure PositiveRows where
  cycle : (D.gl (upperSide D s).key).Cycle (D.gl (lowerSide D s).key) C.outside
    (C.positiveRep D s)
  J : Type g
  I : J → Type g
  gl : ∀ j, I j → Distribution (p.GLProduct T)
  core : J → Distribution (D.gl (lowerSide D s).key).glGroup.X
  detGL : ∀ j, Detected (gl j) (C.positiveChar D s)
  detCore : Detected core (D.gl (lowerSide D s).key).character
  lifts : ∀ h, let U := F.ct h
    let L := upperSide D s
    let Q := lowerSide D s
    ∃ (b : SchwartzBruhat (D.gl L.key).glGroup.X)
      (c : Fin U.n → SchwartzBruhat (D.gl Q.key).glGroup.X),
    (D.L L.key).matching (D.L L.key).principal b (L.atKey rfl h) ∧
    (∀ m, (D.L Q.key).matching (D.L Q.key).principal (c m) (Q.atKey rfl (U.rest m))) ∧
    ∀ E : PrincipalData.Cycle.Expansion C.outside (D.gl Q.key).glGroup,
      (PrincipalFactors.index D x p.residual (pad p.keep s) s : ℂ) • cycle.constant b = E.test →
      ∀ j k, Distribution.tensor (gl j k) (core j) E.contract =
        ∑ m, gl j k (C.gl.tests C.theta (U.gl m)) * core j (c m)

namespace PositiveRows
variable {F} (R : PositiveRows F)

include R in
set_option maxHeartbeats 800000 in
theorem trace (ind : ParabolicChart.InductionTraceStatement.{g,g,max g r,max g r}) :
    F.PositiveTrace := by
  intro h
  obtain ⟨b,c,hb,hc,he⟩ := R.lifts h
  refine ⟨b,c,hb,hc,?_⟩
  let d := (PrincipalFactors.index D x p.residual (pad p.keep s) s : ℂ)
  let Q := D.gl (lowerSide D s).key
  let U := F.ct h
  let v := ∑ m, SchwartzBruhat.tensor (C.gl.tests C.theta (U.gl m)) (c m)
  obtain ⟨E,hE⟩ := PrincipalData.Cycle.Expansion.exists_test (X := C.outside) (H := Q.glGroup)
    (d • R.cycle.constant b)
  have hm (j) (k : R.I j) : Distribution.tensor (R.gl j k) (R.core j) E.contract =
      Distribution.tensor (R.gl j k) (R.core j) v := by
    rw [he E hE.symm]
    simp only [v, U, map_sum, Distribution.tensor_apply_tensor]
  have eq := (R.cycle.trace ind (C.positive_admissible D s) b d E hE.symm).trans
    (Detected.tensor_eq R.detGL R.detCore hm)
  refine eq.trans ?_
  simp only [v, map_sum, Distribution.tensor_apply_tensor]
  exact Finset.sum_congr rfl fun m _ => congrArg (· * Q.character (c m))
    (C.positive_weight D s (U.gl m))

include R in
theorem orbitMap [SecondCountableTopology (B.group x).X] [∀ z, Small.{a} (D.L z).Coset]
    (ind : ParabolicChart.InductionTraceStatement.{g,g,max g r,max g r})
    {Y : D.OrderedCuts x (pad p.keep s)} {Z : D.OrderedCuts p.residual s}
    (M : LeviRows F Y Z) (hd : Y.Descent) (hy : Geometry Y) (hz : Geometry Z)
    (hn : ∀ k, (D.choice x (pad p.keep s)).neg.PrincipalImage D k) :
    Nonempty (C.OrbitMap D s) :=
  M.orbitMap hd hy hz (R.trace ind) hn

end PositiveRows
end ProperInduction.MatrixChart
end Langlands.Endoscopy.Classification.PacketTable
