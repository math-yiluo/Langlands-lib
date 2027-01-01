import Langlands.Stabilization.Descent.DescentRestriction

/-! # From the inertia image test to actual comparisons of representatives -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.Descent

open Endoscopy.Data Endoscopy.Parameter

namespace InertiaDiagram

variable {W : Type} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {R : DescentChart L} {A C : Type} [CommGroup A] [Group C] [TopologicalSpace C]
  {P : InertiaCover L A C} {I : Type} [Group I] {f : I →* W} (D : InertiaDiagram R P f)

private theorem projection_eq_of_difference_eq {a b : A} (h : a * (P.τ a)⁻¹ = b * (P.τ b)⁻¹) :
    R.q (D.k a) = R.q (D.k b) := by
  have he : P.τ (a * b⁻¹) = a * b⁻¹ := by
    rw [map_mul, map_inv, ← mul_inv_eq_one]
    rw [show P.τ a * (P.τ b)⁻¹ * (a * b⁻¹)⁻¹ =
      (a * (P.τ a)⁻¹)⁻¹ * (b * (P.τ b)⁻¹) by
        apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_inv]; abel, h, inv_mul_cancel]
  have hm := D.fixedTorus _ he
  rwa [map_mul D.k, map_inv D.k, map_mul, map_inv, mul_inv_eq_one] at hm

private theorem choose_lift (a : D.eligible) :
    ∃ v : I → A, ∀ w, v w * (P.τ (v w))⁻¹ = D.ρ w a.val * a.val⁻¹ := by
  exact Classical.axiomOfChoice (fun w => (show ∃ b, b * (P.τ b)⁻¹ =
    D.ρ w a.val * a.val⁻¹ from a.property w))

private theorem boundary_pair (b : A) :
    (R.q ∘ D.k ∘ (fun w => D.ρ w b * b⁻¹), R.p (D.k (b * (P.τ b)⁻¹))) =
      restrictPair R f (R.change (R.q (D.k b))) := by
  apply Prod.ext
  · funext w
    change R.q (D.k (D.ρ w b * b⁻¹)) = (R.q (D.k b))⁻¹ * R.C.act₀ (f w) (R.q (D.k b))
    rw [map_mul, map_inv, D.equivariant, map_mul, map_inv, R.actQ, mul_comm]
  · change R.p (D.k (b * (P.τ b)⁻¹)) = R.C.d (R.q (D.k b))
    rw [map_mul, map_inv, D.twist, R.differential]

/-- Changing the second coordinate by the full difference keeps the lift equation valid. -/
private theorem adjust (a b t : A) (w : I) (h : t * (P.τ t)⁻¹ = D.ρ w a * a⁻¹) :
    let v := t * (D.ρ w b * b⁻¹)
    let s := a * (b * (P.τ b)⁻¹)
    v * (P.τ v)⁻¹ = D.ρ w s * s⁻¹ := by
  dsimp only
  simp only [map_mul, map_inv, D.commute]
  rw [← eq_mul_inv_iff_mul_eq.mp h]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

private theorem covering_map :
    ∃ φ : D.FixedClasses →* LocalClasses R f,
      ∀ (a : D.eligible) (v : I → A), (∀ w, v w * (P.τ (v w))⁻¹ = D.ρ w a.val * a.val⁻¹) →
        φ a = D.localPair v a.val := by
  choose u hu using D.choose_lift
  have hsame (a : D.eligible) (v : I → A)
      (hv : ∀ w, v w * (P.τ (v w))⁻¹ = D.ρ w a.val * a.val⁻¹) :
      R.q ∘ D.k ∘ u a = R.q ∘ D.k ∘ v := by
    funext w
    exact D.projection_eq_of_difference_eq ((hu a w).trans (hv w).symm)
  let H := ((restrictPair R f).comp R.change).range
  let g : D.eligible →* LocalClasses R f := MonoidHom.mk' (fun a => D.localPair (u a) a.val) (by
    intro a b
    have hm : ∀ w, (u a w * u b w) * (P.τ (u a w * u b w))⁻¹ =
        D.ρ w (a*b).val * (a*b).val⁻¹ := by
      intro w
      rw [map_mul, mul_inv_rev, show u a w * u b w * ((P.τ (u b w))⁻¹ * (P.τ (u a w))⁻¹) =
        u a w * (P.τ (u a w))⁻¹ * (u b w * (P.τ (u b w))⁻¹) by ac_rfl, hu, hu,
        Subgroup.coe_mul, map_mul, mul_inv_rev]
      ac_rfl
    unfold localPair
    rw [hsame (a*b) (fun w => u a w * u b w) hm, ← map_mul]
    apply congrArg (QuotientGroup.mk' H)
    ext <;> simp)
  have hk : (differences P).comap D.eligible.subtype ≤ g.ker := by
    intro a ha
    obtain ⟨b,hb⟩ := (show ∃ b, b * (P.τ b)⁻¹ = a.val from ha)
    have h : ∀ w, (D.ρ w b * b⁻¹) * (P.τ (D.ρ w b * b⁻¹))⁻¹ = D.ρ w a.val * a.val⁻¹ := by
      intro w
      rw [← hb]
      simpa only [one_mul] using D.adjust 1 b 1 w (by simp)
    change D.localPair (u a) a.val = 1
    unfold localPair
    rw [hsame a (fun w => D.ρ w b * b⁻¹) h, ← hb, D.boundary_pair]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨_,rfl⟩
  refine ⟨QuotientGroup.lift _ g hk, ?_⟩
  intro a v hv
  change D.localPair (u a) a.val = D.localPair v a.val
  unfold localPair
  rw [hsame a v hv]

/-- Conjugation by the twist preserves the centre of the dual group. -/
private theorem twist_preserves_kerP {x : R.T} (hx : R.p x = 1) : R.p (R.θ x) = 1 := by
  have hz := (R.kerP x).mp hx
  apply (R.kerP _).mpr
  refine ⟨R.dual _, Subgroup.mem_centralizer_iff.mpr ?_⟩
  intro g hg
  have hg' : L.twist⁻¹ * g * L.twist ∈ L.dual := by
    change (L.twist⁻¹ * g * L.twist, (1 : W)) ∈ L.group
    simpa only [Prod.mul_def, Prod.fst_inv, Prod.snd_inv, inv_one, one_mul, mul_one]
      using L.twist_conj_inv (g,1) hg
  have hh := Subgroup.mem_centralizer_iff.mp hz.2 _ hg'
  rw [R.twist]
  calc
    _ = L.twist * (L.twist⁻¹ * g * L.twist * R.j x) * L.twist⁻¹ := by group
    _ = _ := by rw [hh]; group

/-- Every restricted total boundary comes from a single covering torus element. -/
private theorem lift_change (b : R.A) :
    ∃ y, restrictPair R f (R.change b) =
      (R.q ∘ D.k ∘ (fun w => D.ρ w y * y⁻¹), R.p (D.k (y * (P.τ y)⁻¹))) := by
  obtain ⟨x,rfl⟩ := R.ontoQ b
  obtain ⟨y,hy⟩ := D.onto x
  have hz : R.p (D.k y * x⁻¹) = 1 := by rw [map_mul, map_inv, hy, mul_inv_cancel]
  have hc (w : I) : R.σ (f w) (D.k y) * (D.k y)⁻¹ = R.σ (f w) x * x⁻¹ := by
    have h := D.unramified w _ hz
    rw [map_mul, map_inv, mul_inv_eq_iff_eq_mul] at h
    rw [h]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  refine ⟨y, ?_⟩
  rw [D.boundary_pair]
  apply Prod.ext
  · funext w
    change (R.q x)⁻¹ * R.C.act₀ (f w) (R.q x) =
      (R.q (D.k y))⁻¹ * R.C.act₀ (f w) (R.q (D.k y))
    rw [← R.actQ, ← R.actQ, mul_comm, mul_comm (R.q (D.k y))⁻¹,
      ← map_inv R.q, ← map_inv R.q, ← map_mul, ← map_mul, hc]
  · change R.C.d (R.q x) = R.C.d (R.q (D.k y))
    rw [R.differential, R.differential, map_mul, map_mul, map_inv, map_inv, hy]
    have hθ : R.p (R.θ (D.k y)) = R.p (R.θ x) := by
      have ht := twist_preserves_kerP (R := R) hz
      rwa [map_mul R.θ, map_inv R.θ, map_mul R.p, map_inv R.p, mul_inv_eq_one] at ht
    rw [hθ]

/-- Absorb the entire local boundary into the covering pair. -/
private theorem representatives {a : A} {v : I → A} {t : I → R.T} {s : R.T}
    (h : ∀ w, v w * (P.τ (v w))⁻¹ = D.ρ w a * a⁻¹)
    (he : D.localPair v a = QuotientGroup.mk' ((restrictPair R f).comp R.change).range
      (R.q ∘ t, R.p s)) :
    ∃ (a : A) (v : I → A), (∀ w, v w * (P.τ (v w))⁻¹ = D.ρ w a * a⁻¹) ∧
      R.p s = R.p (D.k a) ∧ ∀ w, R.q (t w) = R.q (D.k (v w)) := by
  obtain ⟨_,⟨b,rfl⟩,hb⟩ := (QuotientGroup.mk'_eq_mk' _).mp he
  change (R.q ∘ D.k ∘ v, R.p (D.k a)) * restrictPair R f (R.change b) = _ at hb
  obtain ⟨y,hy⟩ := D.lift_change b
  rw [hy] at hb
  refine ⟨a * (y * (P.τ y)⁻¹), fun w => v w * (D.ρ w y * y⁻¹),
    fun w => D.adjust a y (v w) w (h w), ?_, ?_⟩
  · rw [map_mul D.k, map_mul R.p]
    exact congrArg Prod.snd hb.symm
  · intro w
    dsimp only
    rw [map_mul D.k, map_mul R.q]
    exact congrFun (congrArg Prod.fst hb.symm) w

private theorem to_lift {a v : A} {s t : R.T} {w : I}
    (h : v * (P.τ v)⁻¹ = D.ρ w a * a⁻¹) (hs : R.p s = R.p (D.k a))
    (ht : R.q t = R.q (D.k v)) :
    Nonempty (InertiaLift P R.j.range (R.j s) (R.j t) (R.r (f w))) := by
  refine ⟨{ n := D.n w, image := D.image w, fixed := D.fixed w,
            σ := (D.ρ w).toMonoidHom, action := D.action w, commute := D.commute w,
            s' := a, t' := v, relation := h, x := 1, second := ?_, first := ?_ }⟩
  · refine ⟨R.j (s * (D.k a)⁻¹), (R.kerP _).mp (by rw [map_mul,map_inv,hs,mul_inv_cancel]), ?_⟩
    simp only [map_one, inv_one, mul_one, ← D.projection, map_mul, map_inv, inv_mul_cancel_right]
  · have hq := (R.kerQ (t⁻¹ * D.k v)).mp (by rw [map_mul,map_inv,ht,inv_mul_cancel])
    simpa only [map_one, inv_one, mul_one, ← D.projection, map_mul, map_inv] using hq

end InertiaDiagram

open InertiaDiagram

/-- Restriction and the covering map at inertia, with the exact image criterion. -/
theorem descentRestriction : DescentRestrictionStatement := by
  intro W _ _ L R _ A C _ _ _ P I _ f D
  let H := ((restrictPair R f).comp R.change).range
  let g := (QuotientGroup.mk' H).comp ((restrictPair R f).comp (R.project.comp R.liftedCycles.subtype))
  have hg : R.liftedBoundaries ≤ g.ker := by
    intro x hx
    obtain ⟨b,hb⟩ := (show ∃ b, R.change b = R.project x.val from hx)
    change (restrictPair R f (R.project x.val) : LocalClasses R f) = 1
    rw [← hb]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨b,rfl⟩
  let res := QuotientGroup.lift _ g hg
  obtain ⟨φ,hφ⟩ := D.covering_map
  refine ⟨res,φ,fun _ => rfl,hφ,?_⟩
  intro x
  have hiff : res (R.parameter x) ∈ φ.range ↔ ∃ (a : A) (v : I → A),
      (∀ w, v w * (P.τ (v w))⁻¹ = D.ρ w a * a⁻¹) ∧ R.p x.val.2 = R.p (D.k a) ∧
      ∀ w, R.q (x.val.1 (f w)) = R.q (D.k (v w)) := by
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective _ y
      obtain ⟨v,hv⟩ := D.choose_lift a
      rw [QuotientGroup.mk'_apply, hφ a v hv] at hy
      exact D.representatives (t := x.val.1 ∘ f) (s := x.val.2) hv hy
    · rintro ⟨a,v,hv,hs,ht⟩
      let b : D.eligible := ⟨a,fun w => ⟨v w,hv w⟩⟩
      refine ⟨b, (hφ b v hv).trans ?_⟩
      change QuotientGroup.mk' H (R.q ∘ D.k ∘ v, R.p (D.k a)) =
        QuotientGroup.mk' H (R.q ∘ x.val.1 ∘ f, R.p x.val.2)
      exact congrArg (QuotientGroup.mk' H) (Prod.ext (funext fun w => (ht w).symm) hs.symm)
  refine ⟨hiff, ?_⟩
  intro hx w
  obtain ⟨a,v,hv,hs,ht⟩ := hiff.mp hx
  exact D.to_lift (hv w) hs (ht w)

end Langlands.Stabilization.Descent
