import Langlands.Endoscopy.Classification.LocalPrincipalTrace
import Langlands.Endoscopy.SimultaneousTransfer.OrdinaryInductionTraceProof
import Langlands.Endoscopy.SimultaneousTransfer.InductionKernel
import Langlands.BaseChange.TwistedVanDijk.Groups

noncomputable section

namespace Langlands.Endoscopy.Classification.PacketTable.GLComparison

open PrincipalCuts Aubert Aubert.ActualCutComplex TwistedAubert BaseChange
open SimultaneousTransfer SimultaneousTransfer.ParabolicChart HarmonicAnalysis MeasureTheory
open scoped Classical

universe u v w i g r o a b d

private theorem diagonal_eval {I : Type} [DecidableEq I] (V W : I → Type b)
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
    [∀ j, AddCommGroup (W j)] [∀ j, Module ℂ (W j)]
    (ev : ∀ j, W j → V j) {j k : I} (h : k = j) (f : W j) :
    ev k (LinearMap.single ℂ W j f k) =
      LinearMap.single ℂ V j (ev j f) k := by
  subst k
  simp

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {z : B.Swap x} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} {Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D z H}

set_option maxHeartbeats 1200000 in
private theorem cut_trace (ht : InductionTraceStatement.{g,b,max b d,max b d})
    (A : Y.PrincipalData) (h : A.TraceCharts) : A.CutTrace := by
  intro s hs f
  let := H.topology
  let := H.generalLinearTopologicalGroup x.G.degree
  let := H.generalLinearT2Space x.G.degree
  let := H.generalLinearLocallyCompactSpace x.G.degree
  let := Y.disconnected
  let := borel (Langlands.GeneralLinear x.G.degree E.Carrier)
  let : BorelSpace (Langlands.GeneralLinear x.G.degree E.Carrier) := ⟨rfl⟩
  let := h.cutCountable
  let := h.leviCountable s hs
  let Q := A.cut s hs
  let S := Aubert.ActualCutComplex.shape s
  let C := Q.data.chart
  let σ := H.normalizedJacquet S (action H Y.X.A)
  let ρ := Transition.inducing H S (action H Y.X.A)
  let π := (Y.X.termRep s).comp Y.target.symm.toMonoidHom
  let T := cutOperator (diagram H (action H Y.X.A))
    (unsigned H Y.X.θ Y.X.A Y.X.T Y.X.ht Y.X.m Y.X.c) s
  have hadm : IsAdmissible π :=
    isAdmissible_comp_continuousMulEquiv _ Y.target.symm (Y.X.term_admissible s)
  have hm : ∀ m n, (C.root (m * n) : ℂ) = (C.root m : ℂ) * C.root n := by
    intro m n
    rw [h.cutRoot, h.cutRoot, h.cutRoot, map_mul, map_mul, Units.val_mul]
  have hρ (m : Q.M.X) (u : S.unipotentSubgroup E.Carrier) (v : S.JacquetModule (action H Y.X.A)) :
      ρ (TwistedVanDijk.parabolicProduct S (Q.e m, u)) v =
        (C.root m : ℂ) • σ (Q.e m) v := by
    let q := TwistedVanDijk.parabolicProduct S (Q.e m, u)
    change ((H.leviHalfModulus S (S.leviProjection E.Carrier q) : ℂˣ) : ℂ) •
      σ (S.leviProjection E.Carrier q) v = _
    rw [TwistedVanDijk.leviProjection_parabolicProduct, h.cutRoot]
  let R : C.InducedModel (σ.comp Q.e.toMonoidHom) π (Y.jacquetOperator s) T := by
    refine { ev := fun g => { toFun := fun w => Induction.eval _ ρ w (Y.target.symm g)
                              map_add' := fun _ _ => rfl
                              map_smul' := fun _ _ => rfl }
             injective := ?_
             translate := ?_
             twist := ?_
             covariance := ?_
             full := ?_ }
    · intro v w e
      apply Subtype.ext
      apply Subtype.ext
      funext g
      have e' := congrFun e (Y.target g)
      change Induction.eval _ ρ v (Y.target.symm (Y.target g)) =
        Induction.eval _ ρ w (Y.target.symm (Y.target g)) at e'
      rw [Y.target.symm_apply_apply] at e'
      exact e'
    · intro g k w
      change _ = Induction.eval _ ρ w (Y.target.symm (g * k))
      rw [map_mul]
      rfl
    · intro g w
      have hθ : Y.X.θ.symm (Y.target.symm ((D.gl x).twist g)) = Y.target.symm g := by
        apply Y.X.θ.injective
        apply Y.target.injective
        rw [Y.X.θ.apply_symm_apply, Y.target.apply_symm_apply, Y.newTwist, Y.target.apply_symm_apply]
      let V := fun t : Cuts x.G.degree => (Aubert.ActualCutComplex.shape t).JacquetModule (action H Y.X.A)
      let eval := fun (t : Cuts x.G.degree) (a : Term H (action H Y.X.A) t) =>
        Induction.eval _ _ a (Y.target.symm g)
      let q := coefficient H Y.X.θ Y.X.A Y.X.T Y.X.ht Y.X.m s
      change q (Induction.eval _ _ (LinearMap.single ℂ (diagram H (action H Y.X.A)).Obj s w (reflect s))
          (Y.X.θ.symm (Y.target.symm ((D.gl x).twist g)))) = _
      rw [hθ]
      exact congrArg q (diagonal_eval V (diagram H (action H Y.X.A)).Obj eval hs w)
    · intro m u g w
      let u' : S.unipotentSubgroup E.Carrier := ⟨Y.target.symm u.val,
        (Q.radical _).mp (by rw [Y.target.apply_symm_apply]; exact u.property)⟩
      change Induction.eval _ ρ w (Y.target.symm (C.i m * u.val * g)) = _
      rw [map_mul, map_mul, Q.diagonal, Y.target.symm_apply_apply]
      exact (w.1.2 (TwistedVanDijk.parabolicProduct S (Q.e m, u')) (Y.target.symm g)).trans (hρ m u' _)
    · intro F hF J hJ
      let F' := fun g => F (Y.target g)
      have cov : ∀ (q : S.parabolic E.Carrier) g, F' (q.val * g) = ρ q (F' g) := by
        intro q g
        obtain ⟨⟨m,u⟩, rfl⟩ := (TwistedVanDijk.parabolicProductEquiv S).surjective q
        obtain ⟨m,rfl⟩ := Q.e.surjective m
        let u' : C.U := ⟨Y.target u.val, (Q.radical _).mpr u.2⟩
        change F (Y.target ((TwistedVanDijk.parabolicProduct S (Q.e m, u)).val * g)) =
          ρ (TwistedVanDijk.parabolicProduct S (Q.e m, u)) (F' g)
        rw [TwistedVanDijk.coe_parabolicProduct, map_mul, map_mul, hρ]
        have he := hF m u' (Y.target g)
        rw [Q.diagonal] at he
        exact he
      let J' := OpenSubgroup.comap Y.target.toMonoidHom Y.target.continuous J
      have fix : ∀ (k : J') g, F' (g * k.val) = F' g := by
        intro k g
        unfold F'
        rw [map_mul]
        exact hJ ⟨Y.target k.val, k.2⟩ _
      refine ⟨Induction.smoothFunctionOf _ ρ F' cov J' fix, ?_⟩
      intro g
      change F (Y.target (Y.target.symm g)) = F g
      rw [Y.target.apply_symm_apply]
  have tr := ht C (D.gl x).glGroup.haar Q.M.haar h.involutive Q.data.inclusion
    Q.data.measures hm _ _ Q.adm hadm _ _ R f (Q.data.constant f) (Q.data.formula f)
  exact (twistedDistribution_comp_equiv Y.target.symm (D.gl x).glGroup.haar
    (Y.X.termRep s) (Y.X.term_admissible s) hadm T f).symm.trans tr

theorem principalTrace_of_inductionTrace
    (ho : OrdinaryInductionTraceStatement.{g,r})
    (ht : InductionTraceStatement.{g,b,max b d,max b d}) :
    PrincipalTraceStatement.{u,v,w,i,g,r,o,a,b,d} := by
  intro W _ _ K B D x z p _ E H Y A h
  refine ⟨?_, cut_trace ht A h⟩
  intro q hq π t
  let P := A.ordinary q
  let C := A.descent q
  let := h.ordinaryCountable
  let := P.na
  let := P.haar
  let := P.closedM.locallyCompactSpace
  exact ho P.h P.closed (h.unimodular q hq) C.data.chart (connected (B.group x)).haar P.μ
    C.diagonal (fun m => (C.data.inclusion m).trans (C.diagonal m)) C.radical C.data.measures
    (h.ordinaryRoot q hq) _ (P.adm π) (P.indAdm π) t (C.data.constant t) (C.data.formula t)

/-- Both trace identities for principal data with the specified chart normalizations. -/
theorem principalTrace : PrincipalTraceStatement.{u,v,w,i,g,r,o,a,b,d} :=
  principalTrace_of_inductionTrace ordinaryInductionTrace inductionTrace

end Langlands.Endoscopy.Classification.PacketTable.GLComparison
