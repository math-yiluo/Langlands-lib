import Langlands.Endoscopy.TransferFactor.DualTitsCocycle

/-!
# The Galois twist of the dual Tits representatives

Let `grp ⊆ GL_n(ℂ) × W` be a matrix model of an L-group with a pinned splitting
`(j, x, s)` (`IsDualSplitting`) whose simple Tits elements are unique and satisfy the braid
relations (`SimpleLifts`). Let `q : W → Γ` be a homomorphism to a group `Γ` acting on the
cocharacters `Y` by `ρY`, and let `δ : Γ → Aut P` be a lift of this action to automorphisms of
the root pairing (with coweight map `ρY(σ⁻¹)`). Assume that each `s(w)` acts on the dual torus as
`ω_w⁻¹ ∘ σ`, `σ = q(w)`, for some Weyl element `ω_w` (`TwistData`).

Then (Langlands–Shelstad, *On the definition of transfer factors*, §2.1 and §2.6):

* `ω_w` is unique, and `a(w) = n(ω_w)` is the unique family of dual Tits representatives with
  `Int(a(w) s(w)) = σ` on the dual torus (`existsUnique_isGaloisWeylTwist`);
* `a(w)` only depends on `s(w)` and `q(w)` (`lift_eq_of`);
* `s(u)` acts on the dual torus as the automorphism `g_u = ω_u⁻¹ δ(q(u))`, which permutes the
  simple roots, so `s(u) n(ω) s(u)⁻¹ = n(g_u ω g_u⁻¹)` and
  `(a(u) s(u)) (a(v) s(v)) = t(u, v) a(uv) s(uv)` with
  `t(u, v) = ∏ β(-1)` over the positive roots `β` with `δ(q(u))⁻¹ β < 0` and
  `δ(q(u) q(v))⁻¹ β > 0` (`lift_mul_lift`).
-/

noncomputable section

namespace Langlands.Endoscopy.TransferFactor.DualTits

open Multiplicative Langlands.Group Langlands.Group.RootBase Langlands.Endoscopy.Parameter
open scoped Classical

universe u v w x y

section Twist

variable {W : Type u} [Group W] {n : ℕ} {grp : Subgroup (ComplexGL n × W)}
  {ι : Type v} {X : Type w} [AddCommGroup X] {Y : Type x} [AddCommGroup Y]
  {P : RootPairing ι ℤ X Y} [Fintype ι] [P.IsReduced] {b : P.Base}
  {Γ : Type y} [Group Γ] {ρY : Representation ℤ Γ Y} {δ : Γ →* RootPairing.Aut P}
  {q : W →* Γ} {j : (Multiplicative Y →* ℂˣ) →* ComplexGL n}
  {x : ι → Multiplicative ℂ →* ComplexGL n} {s : W → ComplexGL n}

variable (grp P b ρY δ q j x s) in
/-- A pinned splitting with unique simple Tits elements satisfying the braid relations, a lift
`δ` of the Galois action on `Y` to automorphisms of the root pairing, and, for each `w`, a Weyl
element `ω` with `Int(s(w)) = ω⁻¹ ∘ q(w)` on the dual torus. -/
structure TwistData : Prop where
  splitting : IsDualSplitting grp P b j x s
  lifts : SimpleLifts grp b j x
  delta : ∀ σ, (δ σ).toHom.coweightMap = ρY σ⁻¹
  stable : ∀ w, ∃ ω : P.weylGroup, ∀ t, s w * j t * (s w)⁻¹ =
    j (weylDual P ω⁻¹ (t.comp (ρY (q w)⁻¹).toAddMonoidHom.toMultiplicative))

variable (H : TwistData grp P b ρY δ q j x s)
include H

omit [Fintype ι] [P.IsReduced] in
theorem TwistData.autDual_delta (σ : Γ) (t : Multiplicative Y →* ℂˣ) :
    autDual P (δ σ) t = t.comp (ρY σ⁻¹).toAddMonoidHom.toMultiplicative := by
  unfold autDual
  rw [H.delta σ]

/-- The Weyl element `ω_w` with `Int(s(w)) = ω_w⁻¹ ∘ q(w)` on the dual torus. -/
def TwistData.omega (w : W) : P.weylGroup :=
  (H.stable w).choose

/-- The automorphism `g_w = ω_w⁻¹ δ(q(w))` of the root pairing through which `s(w)` acts on the
dual torus. -/
def TwistData.aut (w : W) : RootPairing.Aut P :=
  ((H.omega w)⁻¹ : P.weylGroup) * δ (q w)

omit [Fintype ι] [P.IsReduced] in
theorem TwistData.omega_spec (w : W) (t : Multiplicative Y →* ℂˣ) :
    s w * j t * (s w)⁻¹ =
      j (weylDual P (H.omega w)⁻¹ (t.comp (ρY (q w)⁻¹).toAddMonoidHom.toMultiplicative)) :=
  (H.stable w).choose_spec t

omit [Fintype ι] [P.IsReduced] in
/-- `s(w)` acts on the dual torus as `g_w`. -/
theorem TwistData.conj_section (w : W) (t : Multiplicative Y →* ℂˣ) :
    s w * j t * (s w)⁻¹ = j (autDual P (H.aut w) t) := by
  rw [H.omega_spec, ← H.autDual_delta]
  rfl

omit [Fintype ι] [P.IsReduced] in
/-- The Weyl element `ω_w` is unique. -/
theorem TwistData.eq_omega {w : W} {ω : P.weylGroup}
    (hω : ∀ t, s w * j t * (s w)⁻¹ =
      j (weylDual P ω⁻¹ (t.comp (ρY (q w)⁻¹).toAddMonoidHom.toMultiplicative))) :
    ω = H.omega w := by
  have e : ((ω⁻¹ : P.weylGroup) : RootPairing.Aut P) * δ (q w) = H.aut w := by
    refine autDual_injective P fun t => H.splitting.injective ?_
    rw [← H.conj_section, autDual_mul, H.autDual_delta, hω]
    rfl
  have e' : ((ω⁻¹ : P.weylGroup) : RootPairing.Aut P) = ((H.omega w)⁻¹ : P.weylGroup) :=
    mul_right_cancel e
  exact inv_injective (Subtype.ext e')

omit [Fintype ι] [P.IsReduced] in
/-- `g_w` permutes the simple root homomorphisms. -/
theorem TwistData.conj_root (w : W) {a : ι} (ha : a ∈ b.support) :
    (H.aut w).indexEquiv a ∈ b.support ∧
      ∀ z, s w * x a z * (s w)⁻¹ = x ((H.aut w).indexEquiv a) z := by
  obtain ⟨a', ha', hx⟩ := H.splitting.section_root w a ha
  have e := eq_indexEquiv_of_conj H.splitting.root_hom H.splitting.root_injective
    (H.conj_section w) ha ha' hx
  subst e
  exact ⟨ha', hx⟩

omit [Fintype ι] [P.IsReduced] in
theorem TwistData.aut_mem_support (w : W) : ∀ a ∈ b.support, (H.aut w).indexEquiv a ∈ b.support :=
  fun _ ha => (H.conj_root w ha).1

/-- `g_w` preserves positivity. -/
theorem TwistData.isPos_aut_iff (w : W) (k : ι) : b.IsPos ((H.aut w).indexEquiv k) ↔ b.IsPos k :=
  isPos_indexEquiv_iff b (H.aut w) (H.aut_mem_support w) k

/-- The dual Tits representative `a(w) = n(ω_w)`. -/
def TwistData.lift (w : W) : ComplexGL n :=
  tits H.lifts (H.omega w)

theorem TwistData.isGaloisWeylTwist (w : W) :
    IsGaloisWeylTwist grp P b ρY q j x s w (H.omega w) (H.lift w) := by
  refine ⟨tits_spec H.lifts _, fun t => ?_⟩
  rw [H.omega_spec, TwistData.lift, tits_conj, ← weylDual_mul, mul_inv_cancel, weylDual_one]

/-- A dual Tits representative twisting `s(w)` into `q(w)` is `n(ω_w)`. -/
theorem TwistData.eq_of_isGaloisWeylTwist {w : W} {ω : P.weylGroup} {m : ComplexGL n}
    (hm : IsGaloisWeylTwist grp P b ρY q j x s w ω m) : ω = H.omega w ∧ m = H.lift w := by
  have hmt := eq_tits H.lifts hm.1
  subst hmt
  have e : (ω : RootPairing.Aut P) * H.aut w = δ (q w) := by
    refine autDual_injective P fun t => H.splitting.injective ?_
    rw [H.autDual_delta, autDual_mul, ← weylDual_eq_autDual, ← tits_conj H.lifts,
      ← H.conj_section]
    exact hm.2 t
  have e' : (ω : RootPairing.Aut P) * ((H.omega w)⁻¹ : P.weylGroup) = 1 := by
    rw [TwistData.aut, ← mul_assoc] at e
    exact mul_eq_right.mp e
  have h3 : ω * (H.omega w)⁻¹ = 1 := Subtype.ext (by exact_mod_cast e')
  have hω : ω = H.omega w := mul_inv_eq_one.mp h3
  exact ⟨hω, by rw [TwistData.lift, hω]⟩

/-- **Existence and uniqueness of the twisting representatives** `a(w) = n(ω_T(σ))`. -/
theorem TwistData.existsUnique_isGaloisWeylTwist :
    ∃! a : W → ComplexGL n, ∀ w, ∃ ω, IsGaloisWeylTwist grp P b ρY q j x s w ω (a w) :=
  ⟨H.lift, fun w => ⟨_, H.isGaloisWeylTwist w⟩, fun _ ha =>
    funext fun w => (H.eq_of_isGaloisWeylTwist (ha w).choose_spec).2⟩

omit [Fintype ι] [P.IsReduced] in
theorem TwistData.omega_eq_of {w w' : W} (hs : s w = s w') (hq : q w = q w') :
    H.omega w = H.omega w' :=
  H.eq_omega fun t => by rw [← hs, ← hq]; exact H.omega_spec w t

/-- `a(w)` only depends on `s(w)` and `q(w)`. -/
theorem TwistData.lift_eq_of {w w' : W} (hs : s w = s w') (hq : q w = q w') :
    H.lift w = H.lift w' := by
  rw [TwistData.lift, TwistData.lift, H.omega_eq_of hs hq]

theorem TwistData.lift_mem (w : W) : (H.lift w, (1 : W)) ∈ grp :=
  tits_mem H.splitting.root_hom H.lifts _

omit [Fintype ι] [P.IsReduced] in
theorem TwistData.aut_mul (u v : W) :
    H.aut u * H.aut v =
      ((H.omega u * weylConj P (H.aut u) (H.omega v))⁻¹ : P.weylGroup) * δ (q (u * v)) := by
  simp only [TwistData.aut, InvMemClass.coe_inv, Subgroup.coe_mul, coe_weylConj, map_mul]
  group

omit [Fintype ι] [P.IsReduced] in
/-- The Weyl elements satisfy `ω_{uv} = ω_u · g_u ω_v g_u⁻¹`. -/
theorem TwistData.omega_mul (u v : W) :
    H.omega (u * v) = H.omega u * weylConj P (H.aut u) (H.omega v) := by
  refine (H.eq_omega fun t => ?_).symm
  have e : s (u * v) * j t * (s (u * v))⁻¹ = s u * (s v * j t * (s v)⁻¹) * (s u)⁻¹ := by
    rw [H.splitting.section_mul]
    group
  rw [e, H.conj_section, H.conj_section, ← autDual_mul, H.aut_mul, autDual_mul,
    H.autDual_delta]
  rfl

/-- Conjugation by `s(u)` on the dual Tits representatives. -/
theorem TwistData.section_tits (u : W) (ω : P.weylGroup) :
    s u * tits H.lifts ω * (s u)⁻¹ = tits H.lifts (weylConj P (H.aut u) ω) :=
  tits_conj_aut H.lifts (H.splitting.section_mem u) (H.conj_section u) (H.aut_mem_support u)
    (fun _ ha => (H.conj_root u ha).2) ω

/-- **The product of the twisted sections**:
`(a(u) s(u)) (a(v) s(v)) = t(ω_u, g_u ω_v g_u⁻¹) a(uv) s(uv)`. -/
theorem TwistData.lift_mul_lift (u v : W) :
    (H.lift u * s u) * (H.lift v * s v) =
      j (titsSign b (H.omega u) (weylConj P (H.aut u) (H.omega v))) *
        (H.lift (u * v) * s (u * v)) := by
  have e : (H.lift u * s u) * (H.lift v * s v) =
      tits H.lifts (H.omega u) * (s u * tits H.lifts (H.omega v) * (s u)⁻¹) * (s u * s v) := by
    rw [TwistData.lift, TwistData.lift]
    group
  rw [e, H.section_tits, tits_mul_tits H.splitting.root_hom, ← H.splitting.section_mul,
    TwistData.lift, H.omega_mul, mul_assoc]

/-- The multiplication defect of the twisted sections in terms of the Galois action on the
roots: the product of `β(-1)` over the positive roots `β` with `δ(q(u))⁻¹ β < 0` and
`δ(q(u) q(v))⁻¹ β > 0`. -/
theorem TwistData.titsSign_eq (u v : W) :
    titsSign b (H.omega u) (weylConj P (H.aut u) (H.omega v)) =
      ∏ β ∈ Finset.univ.filter (fun β => b.IsPos β ∧ ¬ b.IsPos ((δ (q u)⁻¹).indexEquiv β) ∧
        b.IsPos ((δ (q u * q v)⁻¹).indexEquiv β)),
        tensorPoint P.toLinearMap (-1) (P.root β) := by
  have e1 : (((H.omega u)⁻¹ : P.weylGroup) : RootPairing.Aut P) = H.aut u * δ (q u)⁻¹ := by
    rw [TwistData.aut, map_inv, mul_inv_cancel_right]
  have e2 : (((H.omega u * weylConj P (H.aut u) (H.omega v))⁻¹ : P.weylGroup) :
      RootPairing.Aut P) = H.aut u * H.aut v * δ (q u * q v)⁻¹ := by
    rw [H.aut_mul, map_inv, ← map_mul, mul_inv_cancel_right]
  unfold titsSign signSet
  refine Finset.prod_congr (Finset.filter_congr fun β _ => ?_) fun _ _ => rfl
  change b.IsPos β ∧ ¬ b.IsPos ((((H.omega u)⁻¹ : P.weylGroup) : RootPairing.Aut P).indexEquiv β) ∧
      b.IsPos ((((H.omega u * weylConj P (H.aut u) (H.omega v))⁻¹ : P.weylGroup) :
        RootPairing.Aut P).indexEquiv β) ↔ _
  rw [e1, e2]
  change b.IsPos β ∧ ¬ b.IsPos ((H.aut u).indexEquiv ((δ (q u)⁻¹).indexEquiv β)) ∧
      b.IsPos ((H.aut u).indexEquiv ((H.aut v).indexEquiv ((δ (q u * q v)⁻¹).indexEquiv β))) ↔ _
  rw [H.isPos_aut_iff, H.isPos_aut_iff, H.isPos_aut_iff]

end Twist

end Langlands.Endoscopy.TransferFactor.DualTits
