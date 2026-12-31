import Langlands.Stabilization.Geometric.Descent.MassDescent
import Langlands.Stabilization.Geometric.Descent.SystemClassSum

/-! # A single class sum with measured descendant factors -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent.MeasuredOrbit

open SimultaneousClass

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.Γ}
    {C : CoefficientFamilies.{u,v,w,r} A} {P : CoefficientSystem.{u,v,w,r} F} {W : P.Resolved}
    (B : W.RawFamilies)
    (h : (⟨G, q.globalKernel, χ, S, T, A, C⟩ : CoefficientCase F) ∈ W.cases)
    (a : χ.OrbitalClass S)

/-- Sum at an orbital label using the measured factors of bounded lifts.
Only the semisimple images of nonzero factors have to form a finite set. -/
def LiftSum : Prop :=
  ∃ b : ↥(atLabel q (A.orbital a) (B.K h)) → ℂ, LiftFactors B h a b ∧
    ((fun c => c.val.project) '' Function.support b).Finite ∧
    C.aEll (A.orbital a) = ∑ᶠ c : ↥(atLabel q (A.orbital a) (B.K h)), c.val.term (b c)

variable {B h a} {c : ↥(atLabel q e (B.K h))} {b : ↥(atLabel q e (B.K h)) → ℂ}
    (hp : UnipotentRawProjectionStatement.{u,v,w,r,u}) (hadm : A.admissibleΓ e)
    (hs : A.semisimple e = A.semisimple (A.orbital a))
    (hag : (B.a h).AgreesOver (q := q) (A.orbital a) (B.K h))

include hp hadm in
theorem ClassLift.realized_term (L : ClassLift B h a c) {v : ℂ} (hv : L.Factor v) :
    ∃ y : InvariantRow A, y.label = e ∧ y.rep.pair.Meets S (B.K h y.rep.i) ∧
      ofPair q S (B.K h) y.key = c.val ∧ (B.a h).Realized y ∧ y.mass (B.K h) = c.val.term v := by
  obtain ⟨y, he, hm, hy, v', hv', hraw⟩ := L.row hadm
  have heq : v' = v := FactorAt.unique hv' hv (B.source L.input.mem) hp
    (B.finite L.input.mem) (W.elliptic L.input.mem)
  subst v'
  refine ⟨{y with raw := B.a h y.rep y.measure}, he, hm, hy, rfl, ?_⟩
  rw [SimultaneousClass.term_eq, ← hraw, ← hy, InvariantRow.mass, mul_assoc]
  rfl

include hp hadm hs hag in
theorem LiftFactors.classMass (hb : LiftFactors B h a b) :
    (B.a h).ClassMass (fun c : ↥(atLabel q e (B.K h)) => c.val.term (b c)) := by
  refine ⟨fun c hw => by rw [term, hw, zero_mul, zero_div], ?_⟩
  intro y he hm hy hw
  let c := ofRow (q := q) y he hm
  obtain ⟨L, hv⟩ := (hb c).2 hw
  obtain ⟨z, _, hn, hz, hr, ht⟩ := L.realized_term hp hadm hv
  exact ht.symm.trans (hag y z ((congrArg A.semisimple he).trans hs) hy hr hm hn
    (ofPair_eq_iff.mp hz.symm) hw).symm

include hadm hs in
theorem SystemCover.mass_unique (U : SystemCover B h a)
    {m n : ↥(atLabel q e (B.K h)) → ℂ} (hm : (B.a h).ClassMass m) (hn : (B.a h).ClassMass n) :
    m = n := by
  funext c
  by_cases hw : c.val.weight = 0
  · exact (hm.zero c hw).trans (hn.zero c hw).symm
  obtain ⟨L⟩ := U.lift hs hw
  obtain ⟨y, he, hk, hy, _⟩ := L.row hadm
  let z : InvariantRow A := {y with raw := B.a h y.rep y.measure}
  have hc : ofRow (q := q) z he hk = c := Subtype.ext hy
  rw [← hc] at hw ⊢
  exact (hm.value z he hk rfl hw).trans (hn.value z he hk rfl hw).symm

include hp hadm hs hag in
theorem SystemCover.factors_of_agrees (U : SystemCover B h a) :
    ∃! b : ↥(atLabel q e (B.K h)) → ℂ, LiftFactors B h a b := by
  have ex (c : ↥(atLabel q e (B.K h))) : ∃ v : ℂ, (c.val.weight = 0 → v = 0) ∧
      (c.val.weight ≠ 0 → ∃ L : ClassLift B h a c, L.Factor v) := by
    by_cases hw : c.val.weight = 0
    · exact ⟨0, fun _ => rfl, fun hn => (hn hw).elim⟩
    obtain ⟨L⟩ := U.lift hs hw
    obtain ⟨_, _, _, _, v, hv, _⟩ := L.row hadm
    exact ⟨v, fun hz => (hw hz).elim, fun _ => ⟨L, hv⟩⟩
  choose b hb using ex
  refine ⟨b, hb, ?_⟩
  intro b' hb'
  have heq := U.mass_unique hadm hs (LiftFactors.classMass hp hadm hs hag hb')
    (LiftFactors.classMass hp hadm hs hag hb)
  funext c
  by_cases hw : c.val.weight = 0
  · exact ((hb' c).1 hw).trans ((hb c).1 hw).symm
  have hh : c.val.term (b' c) = c.val.term (b c) := congrFun heq c
  rw [SimultaneousClass.term_eq, SimultaneousClass.term_eq] at hh
  exact mul_left_cancel₀ (mul_ne_zero hw (inv_ne_zero c.val.componentOrder_ne_zero))
    (mul_left_cancel₀ (inv_ne_zero c.val.unitOrder_ne_zero) hh)

theorem LiftFactors.support_term (hb : LiftFactors B h a b) :
    Function.support (fun c : ↥(atLabel q e (B.K h)) => c.val.term (b c)) = Function.support b := by
  ext c
  change c.val.term (b c) ≠ 0 ↔ b c ≠ 0
  rw [SimultaneousClass.term_eq]
  constructor
  · intro h hz
    exact h (by rw [hz, mul_zero, mul_zero])
  · intro h
    have hw := mt (hb c).1 h
    exact mul_ne_zero (inv_ne_zero c.val.unitOrder_ne_zero)
      (mul_ne_zero (mul_ne_zero hw (inv_ne_zero c.val.componentOrder_ne_zero)) h)

theorem LiftFactors.finite_iff (hb : LiftFactors B h a b) :
    (Function.support (fun c : ↥(atLabel q e (B.K h)) => c.val.term (b c))).Finite ↔
      ((fun c => c.val.project) '' Function.support b).Finite := by
  rw [hb.support_term]
  constructor
  · exact fun hf => hf.image _
  intro hf
  have fibres (t) (ht : t ∈ (fun c => c.val.project) '' Function.support b) :
      {c ∈ atLabel q e (B.K h) | c.project = t}.Finite := by
    obtain ⟨c, hc, rfl⟩ := ht
    obtain ⟨L, _⟩ := (hb c).2 (mt (hb c).1 hc)
    exact L.finite_fibre
  apply ((hf.biUnion fibres).preimage Subtype.val_injective.injOn).subset
  intro c hc
  exact Set.mem_iUnion₂.mpr ⟨c.val.project, ⟨c, hc, rfl⟩, c.property, rfl⟩

include hp in
theorem SystemCover.massData_iff (U : SystemCover B h a) : MassData B h a ↔
    A.admissibleΓ (A.orbital a) ∧ (B.a h).AgreesOver (q := q) (A.orbital a) (B.K h) ∧
    LiftSum B h a := by
  constructor
  · intro O
    obtain ⟨m, hm, hf, he⟩ := O.expansion
    obtain ⟨b, hb, _⟩ := U.factors_of_agrees hp O.admissible rfl O.agrees
    have hmass := U.mass_unique O.admissible rfl hm (hb.classMass hp O.admissible rfl O.agrees)
    subst m
    exact ⟨O.admissible, O.agrees, b, hb, hb.finite_iff.mp hf, he⟩
  · rintro ⟨ha, hg, b, hb, hf, he⟩
    exact ⟨ha, hg, _, hb.classMass hp ha rfl hg, hb.finite_iff.mpr hf, he⟩

end Langlands.Stabilization.Geometric.Descent.MeasuredOrbit
