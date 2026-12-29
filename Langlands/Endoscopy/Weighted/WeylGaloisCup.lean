import Langlands.Endoscopy.Weighted.WeylGaloisSplitting
import Langlands.Endoscopy.Weighted.WeylDescent

/-! # Extension of a logarithmic cup from the reference action -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup
open Principal TorusLogarithm groupCohomology

variable {Γ W : Type*} [TopologicalSpace Γ] {π : W → Γ}

namespace ExtendsLocally
variable {A B : Type*}

theorem const (a : A) : ExtendsLocally π (fun _ => a) :=
  ⟨_, IsLocallyConstant.const a,fun _ => rfl⟩

theorem of_injective {f : W → A} [Nonempty A] (g : A → B) (hg : Function.Injective g)
    (h : ExtendsLocally π (fun w => g (f w))) : ExtendsLocally π f := by
  obtain ⟨u,hu⟩ := hg.hasLeftInverse
  exact ⟨_,h.lc.comp u,fun w => (congrArg u (h.restrict w)).trans (hu _)⟩

theorem pull {Δ T : Type*} [TopologicalSpace Δ] {q : T → Δ} {f : W → A}
    (h : ExtendsLocally π f) (u : T → W) (v : Δ → Γ) (hv : Continuous v)
    (e : ∀ t, π (u t) = v (q t)) : ExtendsLocally q (fun t => f (u t)) := by
  refine ⟨_,h.lc.comp_continuous hv,fun t => ?_⟩
  change h.lift (v (q t)) = _
  rw [← e,h.restrict]

end ExtendsLocally

variable {H : Type} {M U V A B R S : Type*} [Group H] [CommGroup M] [MulDistribMulAction H M]
  [CommGroup U] [CommGroup V] [CommGroup A] [CommGroup B] [CommGroup R] [CommGroup S]
  {X : TorusComplex H U V} {L : TorusComplex H A B} {Y : TorusComplex H R S}
  {p : L.Map Y} {x : (H → U) × V} {z : (H → R) × S}

/-- Along the indicated map to the common acting group, both cochains
and all individual orbits extend locally constantly. -/
structure ExtendsAlong (π : W → Γ) (r : W → H) (X : TorusComplex H U V)
    (p : L.Map Y) (x : (H → U) × V) (z : (H → R) × S) : Prop where
  first : ExtendsLocally π (fun w => x.1 (r w))
  second : ExtendsLocally π (fun w => z.1 (r w))
  geo₀ : ∀ u, ExtendsLocally π (fun w => X.act₀ (r w) u)
  geo₁ : ∀ v, ExtendsLocally π (fun w => X.act₁ (r w) v)
  dual₀ : ∀ u, ExtendsLocally π (fun w => Y.act₀ (r w) u)
  log₀ : ∀ a, ExtendsLocally π (fun w => L.act₀ (r w) a)
  log₁ : ∀ b, ExtendsLocally π (fun w => L.act₁ (r w) b)

namespace ExtendsAlong
variable {r s : W → H}

theorem of_map (h : ExtendsLocally π r) : ExtendsAlong π r X p x z where
  first := h.comp _
  second := h.comp _
  geo₀ u := h.comp (fun a => X.act₀ a u)
  geo₁ v := h.comp (fun a => X.act₁ a v)
  dual₀ u := h.comp (fun a => Y.act₀ a u)
  log₀ u := h.comp (fun a => L.act₀ a u)
  log₁ v := h.comp (fun a => L.act₁ a v)

variable (d : ExtendsAlong π r X p x z)
include d

theorem pull {Δ T : Type*} [TopologicalSpace Δ] {q : T → Δ} (u : T → W) (v : Δ → Γ)
    (hv : Continuous v) (e : ∀ t, π (u t) = v (q t)) : ExtendsAlong q (r ∘ u) X p x z where
  first := d.first.pull u v hv e
  second := d.second.pull u v hv e
  geo₀ a := (d.geo₀ a).pull u v hv e
  geo₁ a := (d.geo₁ a).pull u v hv e
  dual₀ a := (d.dual₀ a).pull u v hv e
  log₀ a := (d.log₀ a).pull u v hv e
  log₁ a := (d.log₁ a).pull u v hv e

variable (e : ExtendsAlong π s X p x z) (hx : X.IsCycle x) (hz : Y.IsCycle z)
include e hx hz in
theorem mul : ExtendsAlong π (fun w => r w * s w) X p x z where
  first := by
    simp only [hx.2.1 (r _) (s _)]
    exact d.first.comp₂ (e.first.diagonal d.geo₀) (· * ·)
  second := by
    simp only [hz.2.1 (r _) (s _)]
    exact d.second.comp₂ (e.second.diagonal d.dual₀) (· * ·)
  geo₀ a := by simp only [map_mul,MulAut.mul_apply]; exact (e.geo₀ a).diagonal d.geo₀
  geo₁ a := by simp only [map_mul,MulAut.mul_apply]; exact (e.geo₁ a).diagonal d.geo₁
  dual₀ a := by simp only [map_mul,MulAut.mul_apply]; exact (e.dual₀ a).diagonal d.dual₀
  log₀ a := by simp only [map_mul,MulAut.mul_apply]; exact (e.log₀ a).diagonal d.log₀
  log₁ a := by simp only [map_mul,MulAut.mul_apply]; exact (e.log₁ a).diagonal d.log₁

variable (h₀ : Function.Surjective p.f₀) (h₁ : Function.Surjective p.f₁)

theorem logarithm : ExtendsLocally π (fun w => (TorusLogCup.lift h₀ h₁ z).l (r w)) :=
  d.second.comp (fun y => (h₀ y).choose)

include e hx in
/-- The logarithmic cup extends on mixed pairs as well as on either
of the two restrictions. Its logarithm is chosen pointwise. -/
theorem cup (E : TorusLogCup X p M) : ExtendsLocally π (fun w =>
    (E.boundary (TorusLogCup.lift h₀ h₁ z) hz).cup x (r w,s w)) := by
  let t := TorusLogCup.lift h₀ h₁ z
  have de := d.mul e hx hz
  have hl := d.logarithm h₀ h₁
  have hb : ExtendsLocally π (fun w => t.b hz (r w)) := by
    apply ExtendsLocally.of_injective Subtype.val Subtype.val_injective
    exact (d.log₁ t.s).comp₂ hl (fun a b => a / t.s / L.d b)
  have hc : ExtendsLocally π (fun w => t.c hz (r w) (s w)) := by
    apply ExtendsLocally.of_injective Subtype.val Subtype.val_injective
    exact (hl.comp₂ ((e.logarithm h₀ h₁).diagonal d.log₀) (· * ·)).comp₂
      (de.logarithm h₀ h₁) (· / ·)
  exact (hb.comp₂ (e.first.diagonal d.geo₀) (fun a u => E.left a u)).comp₂
    (hc.comp₂ (de.geo₁ x.2) (fun a v => E.right a v)) (· * ·)

include hx in
theorem square (E : TorusLogCup X p M) : ExtendsLocally (Prod.map π π) (fun w =>
    (E.boundary (TorusLogCup.lift h₀ h₁ z) hz).cup x (r w.1,r w.2)) := by
  have d₁ := d.pull (q := Prod.map π π) Prod.fst Prod.fst continuous_fst (fun _ => rfl)
  have d₂ := d.pull (q := Prod.map π π) Prod.snd Prod.snd continuous_snd (fun _ => rfl)
  exact d₁.cup d₂ hx hz h₀ h₁ E

end ExtendsAlong

section Twist
variable {G K I : Type*} [Group G] [Group K] {m : CoxeterMatrix I}
  {j i : G →* H} {ρ : K →* H} {α : G →* MulAut K}
  (T : Twist ρ j i α) {q : G → Γ} (d : ExtendsAlong q j X p x z)
  (hw : ExtendsLocally q T.w) (hx : X.IsCycle x) (hz : Y.IsCycle z)

include d hw hx hz in
theorem ExtendsAlong.twist : ExtendsAlong q i X p x z := by
  have h := (ExtendsAlong.of_map (X := X) (p := p) (x := x) (z := z)
    (hw.comp ρ)).mul d hx hz
  exact (show (fun g => ρ (T.w g) * j g) = ⇑i from funext fun g => (T.eq g).symm) ▸ h

variable [Group Γ] [IsTopologicalGroup Γ] [MulDistribMulAction Γ M] [MulDistribMulAction G M]

/-- Compare the locally constant extensions of the reference and placed
cups by a locally constant primitive. All extension tests on the torus
cochains and actions are made at the reference embedding. -/
theorem galois_descent (π : G →* Γ) (hd : DenseRange π)
    (ha : ∀ w (m : M), π w • m = w • m)
    (hl : ∀ m : M, IsLocallyConstant (fun g : Γ => g • m))
    (hj : ∀ g (a : M), j g • a = g • a) (hm : ∀ k (a : M), ρ k • a = a)
    (cs : CoxeterSystem m K)
    (hp : ∀ g b, ∃ c, α g (cs.simple b) = cs.simple c ∧
      j g * ρ (cs.simple b) = ρ (cs.simple c) * j g)
    (E : TorusLogCup X p M) (h₀ : Function.Surjective p.f₀) (h₁ : Function.Surjective p.f₁)
    (test : ∀ b, ReflectionTest E (ρ (cs.simple b)) x z)
    (r : ExtendsAlong π j X p x z) (w : ExtendsLocally π T.w) :
    LocallySplit ((r.square hx hz h₀ h₁ E).lift /
      ((r.twist T w hx hz).square hx hz h₀ h₁ E).lift) := by
  let t := TorusLogCup.lift h₀ h₁ z
  have hv (b) := (test b).localLift h₀ h₁ hz
    (by rw [← map_mul,cs.simple_mul_simple_self,map_one]) (hm _) t
  obtain ⟨S⟩ := exists_splitting ((E.boundary t hz).cup_cycle hx) cs hm hp hv
  refine S.galois T hd ha hl hm hj w ?_ (r.square hx hz h₀ h₁ E).lc
    ((r.twist T w hx hz).square hx hz h₀ h₁ E).lc
    (fun g h => (r.square hx hz h₀ h₁ E).restrict (g,h))
    (fun g h => ((r.twist T w hx hz).square hx hz h₀ h₁ E).restrict (g,h))
  intro k
  exact (ExtendsAlong.of_map (ExtendsLocally.const (ρ k))).cup r hx hz h₀ h₁ E

end Twist
end Langlands.Endoscopy.Weighted.WeylCup
