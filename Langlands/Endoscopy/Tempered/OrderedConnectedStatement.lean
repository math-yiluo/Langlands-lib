import Langlands.Endoscopy.Tempered.SignedStageStatement
import Langlands.Endoscopy.Tempered.SignedRestrictionTraceStatement
import Langlands.Endoscopy.Tempered.CriticalStepStatement
import Langlands.Endoscopy.Tempered.ShiftedRealizationProof
import Langlands.Endoscopy.CoTempered.OrderedSwap

/-! # Connected representatives for the ordered packet calculation -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification CoTempered Packet Whittaker GenericIntertwining
open MeasureTheory HarmonicAnalysis

universe u v k i g r o a j l q b t h s d j' v' t'

namespace OrderedConnected

section Change
variable {G M : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group M] [TopologicalSpace M] [IsTopologicalGroup M] {A : ParabolicModel G M}
    {V : Type r} [AddCommGroup V] [Module ℂ V]

/-- The representative after left multiplication by the Levi image of `m`. -/
def move (w : A.Lift) (m : M) : A.Lift where
  rep := (A.lift m : G) * w.rep
  act := w.act.trans {
    toMulEquiv := MulAut.conj m
    continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const
    continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const }
  acts x := by
    change (A.lift (m * w.act x * m⁻¹) : G) = _
    rw [map_mul, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv,
      w.acts, mul_inv_rev]
    simp only [mul_assoc]

/-- Identify the old Weyl translate with the new one by acting on the
old translate by `m⁻¹`. The inverse changes the domain of the extension. -/
def changeTranslate (π : Representation ℂ M V) (w : A.Lift) (m : M) :
    Representation.Equiv (π.comp w.act.symm.toMonoidHom) (π.comp (move w m).act.symm.toMonoidHom) :=
  let σ := π.comp w.act.symm.toMonoidHom
  let e : V ≃ₗ[ℂ] V := {
    toLinearMap := σ m⁻¹
    invFun := σ m
    left_inv := fun y => by
      change σ m (σ m⁻¹ y) = y
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    right_inv := fun y => by
      change σ m⁻¹ (σ m y) = y
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] }
  Representation.Equiv.mk e (fun n => by
    ext y
    change σ m⁻¹ (σ n y) = σ (m⁻¹ * n * m) (σ m⁻¹ y)
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul,
      mul_inv_cancel_right])

end Change

section Table
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,k,i,g,max g r,o} K} {D : B.Transfers.{u,v,k,i,g,max g r,o,a}}
    (I : OrderedSwap.Reflections B) {x : Key K} (p : B.Presentation x)

/-- Choose the residual correction by the determinant of the pure Weyl part.
This depends on the Weyl element alone, as required by `Operators.lift`. -/
def correction (w : p.Weyl) : (B.group p.residual).X :=
  if h : OrderedSwap.Outer B p.residual then
    if p.component ⟨w,0⟩ ∈ (B.P x).family.plus then 1 else (I p.residual h).ε
  else 1

/-- A single family for all the connected comparisons. The parabolic,
induction and measure are unchanged. -/
abbrev operators (R : D.Operators) : D.Operators where
  linear := R.linear
  model := R.model
  adm := R.adm
  lift p w := move (R.lift p w) (1, correction I p w)
  normalized p w c :=
    let e := changeTranslate (R.linear.inducing p c) (R.lift p w) (1, correction I p w)
    (ParabolicModel.inflate e.toIntertwiningMap).comp (R.normalized p w c)
  extension p w a c :=
    let e := changeTranslate (R.linear.inducing p c) (R.lift p w) (1, correction I p w)
    e.symm.trans (R.extension p w a c)

/-- Change only the representative coordinates of the local system. -/
def system (L : LocalSystem.{u,v,k,i,g,max g r,o,a} W)
    (J : ∀ K, OrderedSwap.Reflections (L.table K)) : LocalSystem.{u,v,k,i,g,max g r,o,a} W :=
  { L with ops := fun K => operators (J K) (L.ops K) }

/-- Keep the word and the outer automorphism in the derived system. -/
def site {L : LocalSystem.{u,v,k,i,g,max g r,o,a} W}
    (J : ∀ K, OrderedSwap.Reflections (L.table K)) {H : Index (Quadratic W)}
    (P : CriticalSite L H) : CriticalSite (system L J) H :=
  ⟨P.ψ, P.p, P.z, P.outer⟩

end Table

/-- The place of `site J P` is definitionally this place for `P.place` and `J H.extension`. -/
abbrev place (P : TablePlace.{u,v,k,i,g,max g r,o,a}) (I : OrderedSwap.Reflections P.B) :
    TablePlace.{u,v,k,i,g,max g r,o,a} :=
  { P with R := operators I P.R }

end OrderedConnected

open OrderedConnected

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 6000000 in
/-- Change the representatives at all places coherently. At a word of total
determinant one this realizes the prescribed residual shift. The full
Whittaker equation is used before finite selection in the new coordinates. -/
def OrderedConnectedStatement : Prop :=
  (∀ {W : Type u} [Group W] [TopologicalSpace W]
      (L : LocalSystem.{u,v,k,i,g,max g r,o,a} W)
      (J : ∀ K, OrderedSwap.Reflections (L.table K)) (C : Comparisons W),
    (system L J).componentClaims C = L.componentClaims C) ∧
  ∀ (P : TablePlace.{u,v,k,i,g,max g r,o,a}) (I : OrderedSwap.Reflections P.B),
    let Q := place P I
    let R := operators I P.R
    let w := P.z.toWeyl
    let x := (P.R.lift P.p w).rep
    let y := (R.lift P.p w).rep
    (∀ c : P.p.Class,
      R.selfMap P.p P.z c = P.R.selfMap P.p P.z c ∧
      BaseChange.twistedDistribution (P.B.group P.x).haar (R.ind P.p c) (R.adm P.p c)
        (R.selfMap P.p P.z c).toLinearMap =
      BaseChange.twistedDistribution (P.B.group P.x).haar (P.R.ind P.p c) (P.R.adm P.p c)
        (P.R.selfMap P.p P.z c).toLinearMap) ∧
    (∀ f, R.value P.p P.z f = P.R.value P.p P.z f) ∧
    (InducedLabels.Supported R P.p P.z ↔ InducedLabels.Supported P.R P.p P.z) ∧
    (∀ [LocallyCompactSpace P.H] [P.haar.IsHaarMeasure] [NonarchimedeanGroup P.H]
        (Y : Q.SelectedSource.{u,v,k,i,g,max g r,o,a,j',v',t'}),
      Y.Geometry.{u,v,k,i,g,max g r,o,a,j,l,q,j',v',t'} →
      (∀ K : OpenSubgroup (P.R.linear.Levi P.p), ∃ L : OpenSubgroup (P.R.linear.Levi P.p),
        IsCompact (L : Set (P.R.linear.Levi P.p)) ∧ L ≤ K) →
      (∀ (c : P.p.Class) (ℓ : functionals Y.N Y.η (P.R.ind P.p c)) v,
        ℓ.val (P.R.selfMap P.p P.z c v) = ℓ.val v) →
      Y.Conditions.{u,v,k,i,g,max g r,o,a,j',v',t',j,l,q}) ∧
    (P.p.component P.z ∈ (P.B.P P.x).family.plus →
      let ε := OrderedSwap.shift I P.p.residual P.z.s₀
      let m : P.R.linear.Levi P.p := (1,ε)
      let e := ((P.R.model P.p).lift m : (P.B.group P.x).X)
      correction I P.p w = ε ∧ y = e * x ∧
      (∀ S : P.SignedSource.{u,v,k,i,g,max g r,o,a,b,t,h,s,d}, S.ε = ε → y = S.corrected) ∧
      (OrderedSwap.Outer P.B P.x →
        (x ∈ P.H ↔ P.p.component ⟨w,0⟩ ∈ (P.B.P P.x).family.plus) →
        (e ∈ P.H ↔ P.z.s₀ ∈ (P.B.P P.p.residual).family.plus) →
        y ∈ P.H ∧ (x ∈ P.H ↔ P.z.s₀ ∈ (P.B.P P.p.residual).family.plus)) ∧
      ∀ c : P.p.Class,
        (R.op P.p P.z c).extension.toLinearMap = P.R.shifted P.p w P.z.s₀ ε c ∧
        (∀ f g, (R.normalized P.p w c f).1.1 g =
          P.R.translate P.p w c m⁻¹ ((P.R.normalized P.p w c f).1.1 g)) ∧
        ∀ [NonarchimedeanGroup (P.B.group P.x).X] (Z : P.R.GenericRealization P.p c)
          (u : Lift Z.model.D Z.model.D), u.rep = y →
          let π := P.R.linear.inducing P.p c
          let τ := Z.model.rep π
          let T := Z.model.toD (Z.model.rep_levi π)
          let N := u.normalizedOperator τ (Z.family τ) (Z.scalar w)
          (∀ f g, (R.normalized P.p w c f).1.1 g =
            Z.model.D.eval (u.act τ) (N (T f)) g) ∧
          ∃ A : (u.act τ).Equiv τ, A.toLinearMap = (R.op P.p P.z c).extension.toLinearMap ∧
            ∀ f, u.selfMap τ N A (T f) = T (R.selfMap P.p P.z c f))

end Langlands.Endoscopy.Tempered
