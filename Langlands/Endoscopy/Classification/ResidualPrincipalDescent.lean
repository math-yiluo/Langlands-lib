import Langlands.Endoscopy.Classification.ResidualPositiveTrace
import Langlands.Endoscopy.Classification.ResidualPrincipalSum

/-! # Parabolic descent on the two principal images -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.ProperInduction.MatrixChart
open HarmonicAnalysis Packet Packet.BlockProjection SimultaneousTransfer Transfers
open CoTempered CoTempered.OrderedResidual ECR.Parabolic
open scoped Classical
universe u v w i g r o a l
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}
    {p : B.ProperInduction x} {T : B.GeneralLinear}
    {P : ParabolicModel (B.group x).X (p.Levi T)}
    [NonarchimedeanGroup (B.group x).X] [SecondCountableTopology (B.group x).X]
    [∀ j, SecondCountableTopology (T.group (B.C.dim (p.gl j))).X]
    (C : p.MatrixChart.{u,v,w,i,g,r,o,l} T P)
    (D : B.Transfers.{u,v,w,i,g,max g r,o,a})
    [∀ z, SecondCountableTopology (D.gl z).glGroup.X]

/-- Compare the contracted constant term only for upper positive tests
in the principal image. A single expansion and joint detecting rows suffice. -/
structure PrincipalDescent (s : A (B.P p.residual).I) where
  F : D.PrincipalFactors C.data x p.residual (pad p.keep s) s
  large : D.OrderedCuts x (pad p.keep s)
  small : D.OrderedCuts p.residual s
  upper : Geometry large
  lower : Geometry small
  descent : large.Descent
  levi : LeviRows F large small
  generate : Result large → ∀ f, B.S.Support (B.P x) (pad p.keep s) f → large.PrincipalSum f
  cycle : (D.gl (upperSide D s).key).Cycle (D.gl (lowerSide D s).key) C.outside
    (C.positiveRep D s)
  I : Type g
  row : I → Distribution (p.GLProduct T × (D.gl (lowerSide D s).key).glGroup.X)
  detects : Detected row (Distribution.tensor (C.positiveChar D s)
    (D.gl (lowerSide D s).key).character)
  compare : ∀ h, (upperSide D s).PrincipalImage D h →
    let L := upperSide D s
    let Q := lowerSide D s
    let U := F.ct h
    ∃ (b : SchwartzBruhat (D.gl L.key).glGroup.X)
      (c : Fin U.n → SchwartzBruhat (D.gl Q.key).glGroup.X)
      (E : PrincipalData.Cycle.Expansion C.outside (D.gl Q.key).glGroup),
      (D.L L.key).matching (D.L L.key).principal b (L.atKey rfl h) ∧
      (∀ m, (D.L Q.key).matching (D.L Q.key).principal (c m) (Q.atKey rfl (U.rest m))) ∧
      (PrincipalFactors.index D x p.residual (pad p.keep s) s : ℂ) • cycle.constant b = E.test ∧
      ∀ j, row j E.contract = row j (∑ m, SchwartzBruhat.tensor
        (C.gl.tests C.theta (U.gl m)) (c m))

namespace PrincipalDescent
variable {C D} [∀ z, Small.{a} (D.L z).Coset]
    {s : A (B.P p.residual).I} (R : C.PrincipalDescent D s)

set_option maxHeartbeats 1000000 in
theorem linked (ind : ParabolicChart.InductionTraceStatement.{g,g,max g r,max g r})
    (h : (D.E x (pad p.keep s)).Tests) (hp : (upperSide D s).PrincipalImage D h.1)
    (hn : (D.choice x (pad p.keep s)).neg.PrincipalImage D h.2) :
    R.F.factors.Linked h (R.F.send h) := by
  obtain ⟨b,c,E,hb,hc,he,hr⟩ := R.compare h.1 hp
  let d := (PrincipalFactors.index D x p.residual (pad p.keep s) s : ℂ)
  let Q := D.gl (lowerSide D s).key
  let U := R.F.ct h.1
  let v := ∑ m, SchwartzBruhat.tensor (C.gl.tests C.theta (U.gl m)) (c m)
  have eq : Distribution.tensor (C.positiveChar D s) Q.character E.contract =
      Distribution.tensor (C.positiveChar D s) Q.character v := by
    rw [← sub_eq_zero, ← map_sub]
    exact R.detects _ fun j => by rw [map_sub, hr j, sub_self]
  have ht : d * (D.L (upperSide D s).key).extendedTheta b =
      ∑ m, PrincipalFactors.weight D C.data x (pad p.keep s) (U.gl m) * Q.character (c m) := by
    refine (R.cycle.trace ind (C.positive_admissible D s) b d E he).trans (eq.trans ?_)
    simp only [v, map_sum, Distribution.tensor_apply_tensor]
    exact Finset.sum_congr rfl fun m _ => congrArg (· * Q.character (c m))
      (C.positive_weight D s (U.gl m))
  obtain ⟨b',hb',eb⟩ := rechart_test (D.stableAt _ (upperSide D s).eq R.F.pos) b h.1 hb
  choose c' hc' ec using fun j => rechart_test (D.stableAt _ (lowerSide D s).eq R.F.pos₀)
    (c j) (U.rest j) (hc j)
  obtain ⟨u,v,hu,hv,eu⟩ := Side.common_match D _ _ R.F.same R.F.neg R.F.neg₀ h.2 hn
  obtain ⟨u',hu',eu'⟩ := rechart_test _ u _ hu
  obtain ⟨v',hv',ev'⟩ := rechart_test _ v _ hv
  refine ⟨R.F.send_pos h, ⟨b',c',hb',hc',?_⟩, ⟨u',v',hu',hv',eu'.trans (eu.trans ev'.symm)⟩⟩
  exact (congrArg (fun z => d * z) eb).trans (ht.trans
    (Finset.sum_congr rfl fun j _ => congrArg
      (fun z => PrincipalFactors.weight D C.data x (pad p.keep s) (U.gl j) * z) (ec j).symm))

omit [∀ z, Small.{a} (D.L z).Coset] in
theorem descend {f : B.S.Test (B.P x).group} (hf : B.S.Support (B.P x) (pad p.keep s) f)
    {n : ℕ} (h : Fin n → (D.E x (pad p.keep s)).Tests)
    (he : R.large.sourceVector f = ∑ j, R.large.targetVector (h j)) :
    MatchesSum (D.E p.residual s) (C.residualMap f) (fun j => R.F.send (h j)) := by
  rw [R.small.matchesSum_iff R.lower (C.residual_support hf)]
  funext δ
  obtain ⟨A,ha,hb⟩ := R.levi.row R.descent δ
  rw [← ha f hf, he, map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => hb (h j)

end PrincipalDescent

/-- Product transfer is applied to the chosen principal sum and to its descent. -/
theorem linkedTests_of_principal [∀ z, Small.{a} (D.L z).Coset]
    (ind : ParabolicChart.InductionTraceStatement.{g,g,max g r,max g r})
    (ord : OrderedResidualStatement.{u,v,w,i,g,max g r,o,a})
    (image : OrderedImageStatement.{u,v,w,i,g,max g r,o,a})
    (lift : OrderedLiftingStatement.{u,v,w,i,g,max g r,o,a})
    (hx : D.ECR2 x) (hy : D.ECR2 p.residual)
    (M : ∀ s, Nonempty (C.PrincipalDescent D s)) : C.LinkedTests D := by
  intro s
  obtain ⟨R⟩ := M s
  obtain ⟨upper,res⟩ := ord image lift R.large R.upper (hx _)
  obtain ⟨lower,_⟩ := ord image lift R.small R.lower (hy _)
  refine ⟨R.F.factors,fun f hf => ?_⟩
  obtain ⟨n,h,he,hp⟩ := R.generate res f hf
  exact ⟨n,h,fun j => R.F.send (h j),(R.large.matchesSum_iff R.upper hf h).mpr he,
    R.descend hf h he,fun j => R.linked ind (h j) (hp j).1 (hp j).2,
    fun _ => ⟨upper.tensorRelation n,lower.tensorRelation n⟩⟩

end Langlands.Endoscopy.Classification.PacketTable.ProperInduction.MatrixChart
