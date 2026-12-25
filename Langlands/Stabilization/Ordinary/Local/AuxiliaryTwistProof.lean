import Langlands.Stabilization.Ordinary.Local.AuxiliaryTwist
import Mathlib.Tactic.Group

/-! # Descent of the inverse square and the auxiliary L-automorphism -/

open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Generic Langlands.Endoscopy.Data

namespace Langlands.Stabilization.Ordinary.Local

universe u v

section

variable {X H W : Type*} [Group H] [Group X] [Group W]

private theorem inverseSquareLaw (T : Subgroup H)
    (ht : ∀ a ∈ T, ∀ b ∈ T, Commute a b)
    (n n' : X → H)
    (hnorm : ∀ x, ∀ t ∈ T, n' x * t * (n' x)⁻¹ ∈ T)
    (hn : ∀ x y, ∃ a ∈ T, a ^ 2 = 1 ∧ n x * n y = a * n (x * y))
    (hn' : ∀ x y, ∃ a ∈ T, a ^ 2 = 1 ∧ n' x * n' y = a * n' (x * y))
    (β : X → H) (he : ∀ x, β x = n' x * (n x)⁻¹) (hβ : ∀ x, β x ∈ T)
    (x y : X) :
    (β (x * y) ^ 2)⁻¹ = (β x ^ 2)⁻¹ * (n' x * (β y ^ 2)⁻¹ * (n' x)⁻¹) := by
  obtain ⟨a, ha, ha2, haeq⟩ := hn x y
  obtain ⟨b, hb, hb2, hbeq⟩ := hn' x y
  have h : b * β (x * y) * a⁻¹ = n' x * β y * (n' x)⁻¹ * β x := by
    calc
      _ = n' x * n' y * (n x * n y)⁻¹ := by
        rw [he, haeq, hbeq]
        group
      _ = _ := by rw [he y, he x]; group
  have h2 := congrArg (fun g => g ^ 2) h
  rw [(ht _ (T.mul_mem hb (hβ _)) _ (T.inv_mem ha)).mul_pow,
      (ht _ hb _ (hβ _)).mul_pow, inv_pow, ha2, hb2, inv_one, one_mul, mul_one,
      (ht _ (hnorm x _ (hβ y)) _ (hβ x)).mul_pow, conj_pow] at h2
  rw [h2, mul_inv_rev, mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc (n' x)]

private theorem lawDescends (p : X →* W) (σ : W →* X) (hp : ∀ w, p (σ w) = w)
    (S : Set X) (hS : Subgroup.closure S = p.ker) (d n' : X → H)
    (hd : ∀ x y, d (x * y) = d x * (n' x * d y * (n' x)⁻¹))
    (hs : ∀ s ∈ S, d s = 1) :
    ∀ x, d (σ (p x)) = d x := by
  have h1 : d 1 = 1 := by
    have hu := hd 1 1
    rw [one_mul, eq_comm, mul_eq_left, mul_inv_eq_one, mul_eq_left] at hu
    exact hu
  have hk (g : X) (hg : g ∈ p.ker) : d g = 1 := by
    rw [← hS] at hg
    induction hg using Subgroup.closure_induction with
    | mem s h => exact hs _ h
    | one => exact h1
    | mul x y _ _ hx hy => simp [hd x y, hx, hy]
    | inv x _ hx =>
      have hi := hd x x⁻¹
      rw [mul_inv_cancel, h1, hx, one_mul, eq_comm, mul_inv_eq_one, mul_eq_left] at hi
      exact hi
  intro x
  have hg : x⁻¹ * σ (p x) ∈ p.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, hp, inv_mul_cancel]
  have h := hd x (x⁻¹ * σ (p x))
  simpa only [mul_inv_cancel_left, hk _ hg, mul_one, mul_inv_cancel] using h

end

section

variable {W : Type u} [Group W] [TopologicalSpace W] {L : MatrixLGroup W}

omit [TopologicalSpace W] in
private theorem conjugate_lifts {g h : ComplexGL L.n} {w : W}
    (hg : (g, w) ∈ L.group) (hh : (h, w) ∈ L.group)
    {c : ComplexGL L.n} (hc : c ∈ center L) :
    g * c * g⁻¹ = h * c * h⁻¹ := by
  have hm : h⁻¹ * g ∈ L.dual := by
    change (h⁻¹ * g, (1 : W)) ∈ L.group
    have hm := L.group.mul_mem (L.group.inv_mem hh) hg
    change (h⁻¹ * g, w⁻¹ * w) ∈ L.group at hm
    rwa [inv_mul_cancel] at hm
  have he := Subgroup.mem_centralizer_iff.mp hc.2 _ hm
  calc
    _ = h * (h⁻¹ * g * c) * g⁻¹ := by group
    _ = _ := by rw [he]; group

private theorem twistAutomorphism (z : W → ComplexGL L.n) (hz : IsCocycle L z) :
    ∃ e : L.group ≃ₜ* L.group,
      (∀ x, (e x).val = (z x.val.2 * x.val.1, x.val.2)) ∧
      (∀ g : L.dual, e (L.includeDual g) = L.includeDual g) := by
  have h1 : z 1 = 1 := by
    have h := hz.2.2 1 L.group.one_mem 1
    change z (1 * 1) = z 1 * ((1 : ComplexGL L.n) * z 1 * 1⁻¹) at h
    rw [one_mul, one_mul, inv_one, mul_one, eq_comm, mul_eq_left] at h
    exact h
  have hm (x : L.group) (t : ComplexGL L.n) (ht : t ∈ L.dual) :
      (t * x.val.1, x.val.2) ∈ L.group := by
    have h : (t * x.val.1, 1 * x.val.2) ∈ L.group :=
      L.group.mul_mem (show (t, (1 : W)) ∈ L.group from ht) x.property
    rwa [one_mul] at h
  let e : L.group ≃ₜ* L.group := {
    toFun := fun x => ⟨_, hm x _ (hz.2.1 x.val.2).1⟩
    invFun := fun x => ⟨_, hm x _ (L.dual.inv_mem (hz.2.1 x.val.2).1)⟩
    left_inv := by
      intro x
      apply Subtype.ext
      change ((z x.val.2)⁻¹ * (z x.val.2 * x.val.1), x.val.2) = x.val
      rw [inv_mul_cancel_left]
    right_inv := by
      intro x
      apply Subtype.ext
      change (z x.val.2 * ((z x.val.2)⁻¹ * x.val.1), x.val.2) = x.val
      rw [mul_inv_cancel_left]
    map_mul' := by
      intro x y
      apply Subtype.ext
      refine Prod.ext ?_ rfl
      change z (x.val.2 * y.val.2) * (x.val.1 * y.val.1) =
        z x.val.2 * x.val.1 * (z y.val.2 * y.val.1)
      rw [hz.2.2 x.val x.property y.val.2]
      group
    continuous_toFun := by
      apply Continuous.subtype_mk
      exact ((hz.1.comp continuous_subtype_val.snd).mul continuous_subtype_val.fst).prodMk
        continuous_subtype_val.snd
    continuous_invFun := by
      apply Continuous.subtype_mk
      exact ((hz.1.comp continuous_subtype_val.snd).inv.mul continuous_subtype_val.fst).prodMk
        continuous_subtype_val.snd }
  refine ⟨e, fun _ => rfl, fun g => ?_⟩
  apply Subtype.ext
  change (z 1 * g.val, (1 : W)) = (g.val, (1 : W))
  rw [h1, one_mul]

end

/-- A single central twist works for every Weyl lift over a given Weil element. -/
theorem auxiliaryTwist : AuxiliaryTwistStatement.{u, v} := by
  intro W _ _ L T _ ht R hR X _ p σ hp S hS n n' hnL hnorm hn hn' β hβ hcont hroot hsign
  let d := fun x => (β x ^ 2)⁻¹
  have hd := inverseSquareLaw T ht n n' hnorm hn hn' β (fun _ => rfl) hβ
  let z := d ∘ σ
  have hdesc : ∀ x, z (p x) = d x :=
    lawDescends p σ hp S hS d n' hd (fun s hs => by simp [d, hsign s hs])
  have hc (w : W) : z w ∈ center L := by
    let t : T := ⟨β (σ w), hβ _⟩
    apply (center L).inv_mem
    have hcent := hR (t ^ 2) (fun α hα => (map_pow α t 2).trans (hroot w α hα))
    simpa only [Subgroup.coe_pow, t] using hcent
  have hz : IsCocycle L z := by
    refine ⟨(hcont.pow 2).inv, hc, ?_⟩
    intro x hx w
    have hm : (n' (σ x.2), x.2) ∈ L.group := by
      simpa only [hp] using hnL (σ x.2)
    have he := conjugate_lifts (L := L) hm hx (hc w)
    change d (σ (x.2 * w)) = d (σ x.2) * (x.1 * z w * x.1⁻¹)
    rw [map_mul, ← he]
    exact hd _ _
  refine ⟨z, hz, hdesc, ?_, twistAutomorphism z hz⟩
  intro x c hct
  rw [hdesc]
  change (β x ^ 2)⁻¹ * β x * c⁻¹ = (β x * c)⁻¹
  rw [(ht _ (hβ x) _ hct).eq, mul_inv_rev]
  group

end Langlands.Stabilization.Ordinary.Local
