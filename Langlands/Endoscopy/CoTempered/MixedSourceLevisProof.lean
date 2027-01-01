import Langlands.Endoscopy.CoTempered.MixedSourceLevis
import Langlands.BaseChange.TwistedVanDijk.Groups

/-! # Realizing principal Levi data in the source chart -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification PacketTable PrincipalCuts
open HarmonicAnalysis TwistedAubert BaseChange
open scoped Classical
universe u v w i g r o a b d lev

namespace MixedSourceLevis
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 400000

section
variable {Q : Type u} (G : Index Q)

private theorem switch_twice (s : Cuts G.degree) (c : Bool) :
    switch G s (switch G s c) = c := by
  unfold switch
  split <;> simp

theorem project_eq (s : Cuts G.degree) (c : Bool) :
    project G s c = label G s c := by
  by_cases hm : merged G s <;> simp [label, base, bit, project, hm]

private theorem bit_switch (s : Cuts G.degree) (c : Bool) :
    switch G (base G s) (bit G s c) = bit G s (switch G s c) := by
  by_cases hm : merged G s
  · have hmid : ¬ middle (s.filter fun j => j ≠ roots G.degree j) := by
      rintro ⟨j,hj,h⟩
      exact (Finset.mem_filter.mp hj).2 h
    simp [bit, base, project, hm, switch, weyl, hmid]
    decide
  · simp [bit, base, project, hm]

private def perm (s : Cuts G.degree) : Equiv.Perm (Indices.{u,lev} G s) where
  toFun w := ⟨⟨switch G s w.down.val, switch_mem G s w.down.property⟩⟩
  invFun w := ⟨⟨switch G s w.down.val, switch_mem G s w.down.property⟩⟩
  left_inv w := by apply ULift.ext; exact Subtype.ext (switch_twice G s w.down.val)
  right_inv w := by apply ULift.ext; exact Subtype.ext (switch_twice G s w.down.val)

private theorem weighted (hs : PrincipalCuts.SignStatement.{u}) (f : Label G → ℂ) :
    (∑ t : {s : Cuts G.degree // reflect s = s}, (-1 : ℂ) ^ PrincipalCuts.rank t.val *
      ∑ w : Indices.{u,lev} G t.val, f (label G t.val w.down.val)) =
      ∑ q ∈ standard G, (-1 : ℂ) ^ splitRank G q * f q := by
  rw [← (hs G).2 f, Finset.sum_subtype (p := fun s : Cuts G.degree => reflect s = s)
    (Finset.univ.filter fun s => reflect s = s) (by simp)]
  refine Finset.sum_congr rfl fun t _ => congrArg (_ * ·) ?_
  rw [← Finset.sum_coe_sort (weyl G t.val)]
  exact Fintype.sum_equiv (show Indices.{u,lev} G t.val ≃ ↥(weyl G t.val) from Equiv.ulift)
    _ _ (fun w => congrArg f (project_eq G t.val w.down.val).symm)

private theorem average_sum (f : Label G → ℂ) :
    (∑ q ∈ standard G, (-1 : ℂ) ^ splitRank G q * ((f q + f (mate G q)) / 2)) =
      ∑ q ∈ standard G, (-1 : ℂ) ^ splitRank G q * f q := by
  have h : ∑ q ∈ standard G, (-1 : ℂ) ^ splitRank G q * f (mate G q) =
      ∑ q ∈ standard G, (-1 : ℂ) ^ splitRank G q * f q := by
    have inv : Function.Involutive (mate G) := by
      rintro ⟨s,c⟩
      exact congrArg (Prod.mk s) (switch_twice G s c)
    refine Finset.sum_bij' (fun q _ => mate G q) (fun q _ => mate G q)
      (fun _ hq => mate_mem G hq) (fun _ hq => mate_mem G hq)
      (fun q _ => inv q) (fun q _ => inv q) (fun _ _ => rfl)
  simp only [← mul_div_assoc, mul_add, ← Finset.sum_div, Finset.sum_add_distrib, h]
  ring

end

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {y x : Key K} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} {Y : GLTransport.{u,v,w,i,g,r,o,a,b,d} D y x H}
    {Z : D.OrderedCuts x 0} {e : Z.rows.Relabel (D.packetRows x 0)}

private theorem ordinary_trace (hi : LocalGroup.InductionCharacterStatement.{g,r})
    (Z : D.OrderedCuts x 0) (e : Z.rows.Relabel (D.packetRows x 0))
    (q : Label x.G) (π : B.S.Irr (B.P x).group) (t : B.S.ConnectedTest (B.P x).group) :
    (Z.ordinaryChart e q).term π (restrict (B.group x) t.val) =
      (Z.ordinaryChart e q).jac π (constant Z e q t) := by
  let j := Z.ambientIndex e q
  have step {L : LocalGroup.{g}} {H : OpenSubgroup L.X} {I : Type}
      (C : LocalGroup.Cuts.{g,r} L H I) (h : H = L.identity) (k : I)
      (ρ : L.Irr.{g,r}) (f : SchwartzBruhat L.X) :
      (C.ordinary h k).term ρ (restrict L f) =
      (C.ordinary h k).jac ρ ((C.ordinaryConstant h k).data.constant (restrict L f)) := by
    have law := C.ordinary_constant_term h k (Finsupp.single ρ 1) f
    simp only [Ordinary.jacSum, LocalGroup.Cuts.levi, Finsupp.linearCombination_single, one_smul] at law
    exact ((C.inducedTrace_eq_term h k (C.ordinary h k) (C.ordinary_same h k) ρ f).symm.trans
      (hi (C.cut k) ((C.cut k).jacquet ρ) (C.admissible k ρ) (C.induced k ρ) f)).trans law.symm
  exact step Z.ambient (B.acting_zero x) j π t.val

private theorem normalized {M : B.Models} {J : B.Duality} (hJ : J = B.duality M)
    (hi : M.Induction x 0 Z.ambient) (e : Z.rows.Relabel (D.packetRows x 0))
    (π : B.S.Irr (B.P x).group) (t : B.S.ConnectedTest (B.P x).group) :
    J.virtual (B.P x) 0 π t.val = ∑ q ∈ standard x.G,
      (-1 : ℂ) ^ splitRank x.G q * (Z.ordinaryChart e q).term π (restrict (B.group x) t.val) := by
  subst J
  have ht : B.S.Support (B.P x) 0 t.val :=
    fun _ => ⟨fun _ => t.property, fun hn => (hn (B.P x).family.plus.zero_mem).elim⟩
  refine (hi π t.val ht).trans (Z.ambient.alternating_eq_terms (B.acting_zero x) x.G
    (Z.ordinaryChart e) (Z.principalLabels e).val (Z.principalLabels e).property ?_ π t.val)
  intro j
  simp only [Transfers.OrderedCuts.ordinaryChart, Z.ambientIndex_label e j]
  exact Z.ambient.ordinary_same (B.acting_zero x) j

private abbrev Std (G : Index (Quadratic W)) := ULift.{lev} ↥(standard G)

private abbrev Tests (Z : D.OrderedCuts x 0) (e : Z.rows.Relabel (D.packetRows x 0))
    (s : Cuts x.G.degree) := ULift.{b} (∀ c : Bool, Test Z e (s,c))

private def average (Z : D.OrderedCuts x 0) (e : Z.rows.Relabel (D.packetRows x 0))
    (q : Label x.G) : (B.S.Irr (B.P x).group →₀ ℂ) →ₗ[ℂ] (Tests.{u,v,w,i,g,r,o,a,b} Z e q.1 → ℂ) where
  toFun v ψ := ((Z.ordinaryChart e q).jacSum v (ψ.down q.2) +
    (Z.ordinaryChart e (mate x.G q)).jacSum v (ψ.down (mate x.G q).2)) / 2
  map_add' v w := by
    funext ψ
    rw [map_add, map_add]
    erw [Pi.add_apply, Pi.add_apply, Pi.add_apply]
    ring
  map_smul' c v := by
    funext ψ
    rw [map_smul, map_smul]
    erw [Pi.smul_apply, Pi.smul_apply, Pi.smul_apply]
    simp only [RingHom.id_apply, smul_eq_mul]
    ring

private def target (hs : PrincipalCuts.SignStatement.{u})
    (t : {s : Cuts x.G.degree // reflect s = s}) (w : Indices.{u,lev} x.G t.val) :
    Std.{u,lev} x.G :=
  ⟨⟨label x.G t.val w.down.val, (project_eq x.G t.val w.down.val) ▸
      (hs x.G).1 t.val t.property w.down.val w.down.property⟩⟩

section
open Aubert Aubert.ActualCutComplex SimultaneousTransfer SimultaneousTransfer.ParabolicChart MeasureTheory

private theorem diagonal_eval {I : Type} [DecidableEq I] (V W : I → Type b)
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
    [∀ j, AddCommGroup (W j)] [∀ j, Module ℂ (W j)]
    (ev : ∀ j, W j → V j) {j k : I} (h : k = j) (f : W j) :
    ev k (LinearMap.single ℂ W j f k) =
      LinearMap.single ℂ V j (ev j f) k := by
  subst k
  simp

set_option maxHeartbeats 1200000 in
private theorem cut_trace (ht : InductionTraceStatement.{g,b,max b d,max b d})
    (A : Charts Z e Y) (h : A.TraceCharts) : A.CutTrace := by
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
  let R : C.InducedModel (σ.comp Q.e.toMonoidHom) π (jacquetOperator Y s) T := by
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

end

namespace Charts
variable (A : Charts Z e Y) (hs : PrincipalCuts.SignStatement.{u}) (hr : Realizable Z e)

private def levisData : TransportLevis.{u,v,w,i,g,r,o,a,b,d,max g b} Y where
  Std := Std.{u,max g b} x.G
  rank q := splitRank x.G q.down.val
  indJac q := Finsupp.linearCombination ℂ fun π => (hr _ q.down.property π).choose
  LeviTest q := Tests.{u,v,w,i,g,r,o,a,b} Z e q.down.val.1
  constant q t := ⟨fun c => constant Z e (q.down.val.1,c) t⟩
  jacquet q := average Z e q.down.val
  Weyl t := Indices.{u,max g b} x.G t.val
  target t w := target.{u,max g b} (x := x) hs t w
  TwistedTest t := ULift.{g} (SchwartzBruhat (A.cut t.val t.property).M.X)
  twistedConstant t f := ⟨(A.cut t.val t.property).data.constant f⟩
  twistedJacquet t φ := (A.cut t.val t.property).jac φ.down
  matching t w φ ψ :=
    (∀ R ∈ A.levis t.val t.property w.down.val,
      R.Matches φ.down (ψ.down (bit x.G t.val w.down.val))) ∧
    (∀ R ∈ A.levis t.val t.property (switch x.G t.val w.down.val),
      R.Matches φ.down (ψ.down (bit x.G t.val (switch x.G t.val w.down.val))))

private theorem signs : (A.levisData hs hr).Signs := by
  intro m
  let f : Label x.G → ℂ := fun q => if q = m.down.val then 1 else 0
  have h := weighted.{u,max g b} x.G hs f
  simp only [f, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', m.down.property, ite_true] at h
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun t _ => congrArg (_ * ·) ?_
  rw [← Finset.sum_boole]
  refine Finset.sum_congr rfl fun w _ => ?_
  have iff : (A.levisData hs hr).target t w = m ↔ label x.G t.val w.down.val = m.down.val :=
    ⟨fun h => congrArg (fun q : Std.{u,max g b} x.G => q.down.val) h,
      fun h => ULift.ext (Subtype.ext h)⟩
  exact if_congr iff rfl rfl

private theorem induction (hi : LocalGroup.InductionCharacterStatement.{g,r}) :
    (A.levisData hs hr).Induction := by
  intro q v t
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [map_add, Pi.add_apply, hv, hw]
  | single π c =>
    change B.S.realize _ (Finsupp.linearCombination ℂ (fun π => (hr _ q.down.property π).choose)
      (Finsupp.single π c)) t.val =
      average Z e q.down.val (Finsupp.single π c)
        (⟨fun i => constant Z e (q.down.val.1,i) t⟩ : Tests.{u,v,w,i,g,r,o,a,b} Z e q.down.val.1)
    rw [Finsupp.linearCombination_single, map_smul, Pi.smul_apply, smul_eq_mul,
      (hr _ q.down.property π).choose_spec t, ordinary_trace hi, ordinary_trace hi]
    simp only [average, LinearMap.coe_mk, AddHom.coe_mk, Ordinary.jacSum]
    erw [Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_div_assoc, mul_add]
    rfl

private theorem dual {J : B.Duality} {M : B.Models} (hJ : J = B.duality M)
    (hi : M.Induction x 0 Z.ambient) : (A.levisData hs hr).Dual J := by
  intro v t
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [map_add, Pi.add_apply, hv, hw, mul_add, Finset.sum_add_distrib]
  | single π c =>
    let f := fun q => (Z.ordinaryChart e q).term π (restrict (B.group x) t.val)
    rw [J.realize_single, normalized hJ hi e, ← average_sum x.G f, Finset.mul_sum,
      ← Finset.sum_coe_sort (standard x.G)]
    apply Fintype.sum_equiv (show ↥(standard x.G) ≃ Std.{u,max g b} x.G from Equiv.ulift.symm)
    intro q
    simp only [levisData, Equiv.ulift_symm_apply, Finsupp.linearCombination_single,
      map_smul, Pi.smul_apply, smul_eq_mul]
    rw [(hr _ q.property π).choose_spec t]
    exact mul_left_comm _ _ _

private theorem jacquet (hj : A.Jacquet) : (A.levisData hs hr).Jacquet := by
  intro t v hv φ ψ hm
  let P := perm.{u,max g b} x.G t.val
  let z (w : Indices.{u,max g b} x.G t.val) (i : Bool) :=
    (Z.ordinaryChart e (base x.G t.val,i)).jacSum v ((ψ w).down i)
  have h₁ : (A.cut t.val t.property).jac φ.down =
      ∑ w : Indices.{u,max g b} x.G t.val, z w (bit x.G t.val w.down.val) :=
    hj t.val t.property v hv φ.down (fun w => (ψ w).down (bit x.G t.val w.down.val))
      (fun w => (hm w).1)
  have h₂ : (A.cut t.val t.property).jac φ.down =
      ∑ w : Indices.{u,max g b} x.G t.val,
        z w (switch x.G (base x.G t.val) (bit x.G t.val w.down.val)) := by
    let τ := fun w : Indices.{u,max g b} x.G t.val =>
      (ψ (P.symm w)).down (bit x.G t.val w.down.val)
    have hτ : ∀ w : Indices.{u,max g b} x.G t.val, ∀ R ∈ A.levis t.val t.property w.down.val, R.Matches φ.down (τ w) := by
      intro w
      obtain ⟨w,rfl⟩ := P.surjective w
      unfold τ
      rw [P.symm_apply_apply]
      exact (hm w).2
    refine (hj t.val t.property v hv φ.down τ hτ).trans ?_
    symm
    apply Fintype.sum_equiv P
    intro w
    unfold τ
    rw [P.symm_apply_apply, bit_switch]
    rfl
  change (A.cut t.val t.property).jac φ.down =
    ∑ w : Indices.{u,max g b} x.G t.val, (z w (bit x.G t.val w.down.val) +
      z w (switch x.G (base x.G t.val) (bit x.G t.val w.down.val))) / 2
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← h₁, ← h₂]
  ring

end Charts
end MixedSourceLevis

open MixedSourceLevis

set_option maxHeartbeats 2400000 in
theorem mixedSourceLevis : MixedSourceLevisStatement.{u,v,w,i,g,r,o,a,b,d} := by
  intro hs hi htr W _ _ K B D p _ E H x y β X J M Z e A hJ hM hr hp hd ht hj
  refine ⟨A.levisData hs hr, fun t f => cut_trace htr A ht t.val t.property f, A.induction hs hr hi,
    ?_, A.jacquet hs hr hj, A.signs hs hr, A.dual hs hr hJ hM⟩
  intro t f h hm w
  have hc := hd t.val t.property f h ((hp f h).mp hm)
  exact ⟨hc _ w.down.property, hc _ (switch_mem x.G t.val w.down.property)⟩

end Langlands.Endoscopy.CoTempered
