import Langlands.Endoscopy.TransferFactor.ChiChoiceChange
import Langlands.Endoscopy.TransferFactor.ChiCochainCoboundaryProof
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Independence of the χ-data cochain from the choices (Langlands–Shelstad §2.5)

Proof of `ChiChoiceChangeStatement`: the cochain `chiCochain` changes by an explicit
1-coboundary when the choices `(Λ, S, v₀, v₁)` change. The change of `Λ` and `S` (with `v₀, v₁`
conjugated along) is `chiCochain_change`, the change of `v₀, v₁` is `chiCochain_vchange`, and
`chiChoiceChange` composes them. -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.TransferFactor

open Multiplicative

universe u v w x y

namespace ChiChoiceChange

open ChiCochainCoboundary

section Cohom

variable {W : Type u} [Group W] {Γ : Type v} [Group Γ] (q : W →* Γ)
  {Y : Type x} [AddCommGroup Y] (ρY : Representation ℤ Γ Y)

/-- `r'` is `r` times the coboundary `w ↦ h · (w h)⁻¹` of some `h ∈ T̂`. -/
def IsCohom (r r' : W → Multiplicative Y →* ℂˣ) : Prop :=
  ∃ h : Multiplicative Y →* ℂˣ, ∀ w, r' w = h * r w * (dualAct q ρY w h)⁻¹

theorem IsCohom.trans {r r' r'' : W → Multiplicative Y →* ℂˣ} (h₁ : IsCohom q ρY r r')
    (h₂ : IsCohom q ρY r' r'') : IsCohom q ρY r r'' := by
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  refine ⟨b * a, fun w => ?_⟩
  rw [hb, ha, dualAct_mul, T_mul_inv]
  refine MonoidHom.ext fun y => ?_
  simp only [MonoidHom.mul_apply, MonoidHom.inv_apply]
  ac_rfl

/-- Products of cochains that differ by coboundaries differ by the coboundary of the product. -/
theorem prod_cohom {I : Type*} (s : Finset I) (f f' : I → W → Multiplicative Y →* ℂˣ)
    (h : I → Multiplicative Y →* ℂˣ)
    (hh : ∀ i ∈ s, ∀ w, f' i w = h i * f i w * (dualAct q ρY w (h i))⁻¹) (w : W) :
    ∏ i ∈ s, f' i w =
      (∏ i ∈ s, h i) * (∏ i ∈ s, f i w) * (dualAct q ρY w (∏ i ∈ s, h i))⁻¹ := by
  rw [Finset.prod_congr rfl fun i hi => hh i hi w, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, dualAct_prod, T_prod_inv]

end Cohom

section VChange

variable {W : Type u} [Group W] {Γ : Type v} [Group Γ] {q : W →* Γ}
  {X : Type w} [AddCommGroup X] {ρ : Representation ℤ Γ X} {R : Finset X} {χ : X → W → ℂˣ}
  {α : X}

theorem chiSection_one (hχ : IsWeilChiDatum q ρ R χ) (hα : α ∈ R) {v₀ v₁ : W}
    (htr : IsRightTransversalIn (plusStabilizer q ρ α) (pmStabilizer q ρ α) {v₀, v₁})
    (hv₀ : v₀ ∈ plusStabilizer q ρ α) : chiSection q ρ χ α v₀ v₁ 1 = 1 := by
  rw [chiSection_plus htr hv₀ (one_mem _), mul_one, mul_inv_cancel, chi_one hχ hα]

open Classical in
/-- Change of `v₀, v₁` (LS §2.5): the new section agrees with the old one on `W_{+α}` and is
the old one times the constant `χ_α(v₀' v₀⁻¹) χ_α(v₁ v₁'⁻¹)` on `W_{±α} \ W_{+α}`. -/
theorem chiSection_vchange (hχ : IsWeilChiDatum q ρ R χ) (hα : α ∈ R) {v₀ v₁ v₀' v₁' : W}
    (htr : IsRightTransversalIn (plusStabilizer q ρ α) (pmStabilizer q ρ α) {v₀, v₁})
    (hv₀ : v₀ ∈ plusStabilizer q ρ α)
    (htr' : IsRightTransversalIn (plusStabilizer q ρ α) (pmStabilizer q ρ α) {v₀', v₁'})
    (hv₀' : v₀' ∈ plusStabilizer q ρ α) {u : W} (hu : u ∈ pmStabilizer q ρ α) :
    chiSection q ρ χ α v₀' v₁' u = chiSection q ρ χ α v₀ v₁ u *
      (if u ∈ plusStabilizer q ρ α then 1 else χ α (v₀' * v₀⁻¹) * χ α (v₁ * v₁'⁻¹)) := by
  by_cases h : u ∈ plusStabilizer q ρ α
  · simp only [h, ↓reduceIte]
    rw [mul_one, chiSection_plus htr' hv₀' h, chiSection_plus htr hv₀ h,
      chi_conj_fix hχ hα hv₀' h, chi_conj_fix hχ hα hv₀ h]
  · simp only [h, ↓reduceIte]
    rw [chiSection_minus htr' hv₀' hu h, chiSection_minus htr hv₀ hu h]
    obtain ⟨m, hv₁⟩ := minus_facts htr hv₀ hu h
    obtain ⟨-, hv₁'⟩ := minus_facts htr' hv₀' hu h
    have m₁ : v₁ * v₁'⁻¹ ∈ plusStabilizer q ρ α := mul_inv_mem_plus_of_flip q ρ hv₁ hv₁'
    have m₀ : v₀' * v₀⁻¹ ∈ plusStabilizer q ρ α := mul_mem hv₀' (inv_mem hv₀)
    have e : v₀' * u * v₁'⁻¹ = (v₀' * v₀⁻¹) * ((v₀ * u * v₁⁻¹) * (v₁ * v₁'⁻¹)) := by group
    rw [e, hχ.map_mul α hα _ m₀ _ (mul_mem m m₁), hχ.map_mul α hα _ m _ m₁]
    ac_rfl

variable {Y : Type x} [AddCommGroup Y] (ρY : Representation ℤ Γ Y) (pair : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ)

open Classical in
/-- The action of `w` on a product `∏_{t ∈ S} f(t) ⊗ σ_t⁻¹ α` over a transversal `S` of
`W_{±α} \ W`, after the bijection `t ↦ t'` of `S` given by `t w = u_t(w) t'`. -/
theorem dualAct_orbitProd (hpair : ∀ σ x y, pair (ρ σ x) (ρY σ y) = pair x y) {S : Finset W}
    (hS : IsRightTransversalIn (pmStabilizer q ρ α) Set.univ (S : Set W)) (f : W → ℂˣ)
    (w : W) :
    dualAct q ρY w (∏ t ∈ S, tensorPoint pair (f t) (ρ (q t)⁻¹ α)) =
      ∏ t ∈ S, tensorPoint pair
        (if cosetCocycle (pmStabilizer q ρ α) S t w ∈ plusStabilizer q ρ α then
          f (cosetRep (pmStabilizer q ρ α) S (t * w))
        else (f (cosetRep (pmStabilizer q ρ α) S (t * w)))⁻¹) (ρ (q t)⁻¹ α) := by
  rw [dualAct_prod]
  symm
  refine Finset.prod_nbij' (fun t => cosetRep (pmStabilizer q ρ α) S (t * w))
    (fun t => cosetRep (pmStabilizer q ρ α) S (t * w⁻¹)) ?_ ?_ ?_ ?_ ?_
  · intro t _
    exact cosetRep_mem hS _
  · intro t _
    exact cosetRep_mem hS _
  · intro t ht
    exact cosetRep_mul_inv hS ht w
  · intro t ht
    simpa using cosetRep_mul_inv hS ht w⁻¹
  · intro t _
    rw [dualAct_tensorPoint q ρ ρY pair hpair, tensorPoint_act_rep q ρ pair hS]

/-- LS §2.5, change of `v₀, v₁`: the orbit cochain changes by the coboundary of
`h = ∏_{t ∈ S} d ⊗ σ_t⁻¹ α`, where `d² = χ_α(v₀' v₀⁻¹) χ_α(v₁ v₁'⁻¹)`. -/
theorem orbitCochain_vchange (hpair : ∀ σ x y, pair (ρ σ x) (ρY σ y) = pair x y)
    (hχ : IsWeilChiDatum q ρ R χ) (hα : α ∈ R) {S : Finset W}
    (hS : IsRightTransversalIn (pmStabilizer q ρ α) Set.univ (S : Set W)) {v₀ v₁ v₀' v₁' : W}
    (htr : IsRightTransversalIn (plusStabilizer q ρ α) (pmStabilizer q ρ α) {v₀, v₁})
    (hv₀ : v₀ ∈ plusStabilizer q ρ α)
    (htr' : IsRightTransversalIn (plusStabilizer q ρ α) (pmStabilizer q ρ α) {v₀', v₁'})
    (hv₀' : v₀' ∈ plusStabilizer q ρ α) :
    ∃ h : Multiplicative Y →* ℂˣ, ∀ w, orbitCochain q ρ pair χ α S v₀' v₁' w =
      h * orbitCochain q ρ pair χ α S v₀ v₁ w * (dualAct q ρY w h)⁻¹ := by
  classical
  obtain ⟨z, hz⟩ := IsAlgClosed.isSquare
    ((χ α (v₀' * v₀⁻¹) * χ α (v₁ * v₁'⁻¹) : ℂˣ) : ℂ)
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hz
    exact Units.ne_zero _ hz
  have hd : Units.mk0 z hz0 * Units.mk0 z hz0 = χ α (v₀' * v₀⁻¹) * χ α (v₁ * v₁'⁻¹) :=
    Units.ext (by rw [Units.val_mul, Units.val_mk0, hz])
  refine ⟨∏ t ∈ S, tensorPoint pair (Units.mk0 z hz0) (ρ (q t)⁻¹ α), fun w => ?_⟩
  rw [dualAct_orbitProd ρY pair hpair hS, T_prod_inv, orbitCochain, orbitCochain,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [chiSection_vchange hχ hα htr hv₀ htr' hv₀' (cosetCocycle_mem hS t w),
    ← tensorPoint_inv_left, ← tensorPoint_mul_left, ← tensorPoint_mul_left]
  congr 1
  split_ifs with h
  · rw [mul_one, mul_comm (Units.mk0 z hz0), mul_inv_cancel_right]
  · rw [inv_inv, ← hd]
    ac_rfl

/-- LS §2.5, change of `v₀, v₁` for all orbits: with `Λ` and `S` fixed, the cochain `r_p`
changes by a coboundary. -/
theorem chiCochain_vchange (hpair : ∀ σ x y, pair (ρ σ x) (ρY σ y) = pair x y)
    (hχ : IsWeilChiDatum q ρ R χ) {Λ : Finset X} {S : X → Finset W} {v₀ v₁ v₀' v₁' : X → W}
    (hc : IsChiChoice q ρ R Λ S v₀ v₁) (hc' : IsChiChoice q ρ R Λ S v₀' v₁') (p : X → Prop) :
    IsCohom q ρY (chiCochain q ρ pair R χ p Λ S v₀ v₁) (chiCochain q ρ pair R χ p Λ S v₀' v₁') := by
  have key : ∀ α, ∃ h : Multiplicative Y →* ℂˣ, α ∈ Λ → ∀ w,
      orbitCochain q ρ pair χ α (S α) (v₀' α) (v₁' α) w =
        h * orbitCochain q ρ pair χ α (S α) (v₀ α) (v₁ α) w * (dualAct q ρY w h)⁻¹ := by
    intro α
    by_cases hα : α ∈ Λ
    · obtain ⟨h, hh⟩ := orbitCochain_vchange ρY pair hpair hχ (hc.subset hα)
        (hc.transversal α hα) (hc.pm_transversal α hα) (hc.v₀_mem α hα)
        (hc'.pm_transversal α hα) (hc'.v₀_mem α hα)
      exact ⟨h, fun _ => hh⟩
    · exact ⟨1, fun h => absurd h hα⟩
  choose h hh using key
  refine ⟨∏ α ∈ Λ, h α, fun w => ?_⟩
  have e := prod_cohom q ρY Λ (fun α w => orbitCochain q ρ pair χ α (S α) (v₀ α) (v₁ α) w)
    (fun α w => orbitCochain q ρ pair χ α (S α) (v₀' α) (v₁' α) w) h
    (fun α hα w => hh α hα w) w
  simp only [chiCochain]
  rw [e]
  refine MonoidHom.ext fun y => ?_
  simp only [MonoidHom.mul_apply, MonoidHom.inv_apply]
  ac_rfl

end VChange

section Conj

variable {W : Type u} [Group W] {Γ : Type v} [Group Γ] {q : W →* Γ}
  {X : Type w} [AddCommGroup X] {ρ : Representation ℤ Γ X}

theorem conj_inv_conj (g x : W) : g⁻¹ * (g * x * g⁻¹) * g = x := by group

theorem inv_apply_eq_iff (σ : Γ) (a b : X) : ρ σ⁻¹ a = b ↔ a = ρ σ b := by
  constructor
  · rintro rfl
    rw [ρ.self_inv_apply]
  · rintro rfl
    rw [ρ.inv_self_apply]

theorem act_conj (g x : W) (β : X) :
    ρ (q (g⁻¹ * x * g)) β = ρ (q g)⁻¹ (ρ (q x) (ρ (q g) β)) := by
  simp only [map_mul, map_inv, Module.End.mul_apply]

/-- For `α' = ±σ_g α`, conjugation by `g` carries `W_{+α}` onto `W_{+α'}`. -/
theorem mem_plus_conj {α α' : X} {g : W} (hg : α' = ρ (q g) α ∨ α' = -ρ (q g) α) (x : W) :
    x ∈ plusStabilizer q ρ α' ↔ g⁻¹ * x * g ∈ plusStabilizer q ρ α := by
  rw [mem_plusStabilizer, mem_plusStabilizer, act_conj, inv_apply_eq_iff]
  rcases hg with rfl | rfl
  · exact Iff.rfl
  · rw [map_neg, neg_inj]

/-- For `α' = ±σ_g α`, conjugation by `g` carries `W_{±α}` onto `W_{±α'}`. -/
theorem mem_pm_conj {α α' : X} {g : W} (hg : α' = ρ (q g) α ∨ α' = -ρ (q g) α) (x : W) :
    x ∈ pmStabilizer q ρ α' ↔ g⁻¹ * x * g ∈ pmStabilizer q ρ α := by
  rw [mem_pmStabilizer, mem_pmStabilizer, act_conj, inv_apply_eq_iff, inv_apply_eq_iff, map_neg]
  rcases hg with rfl | rfl
  · exact Iff.rfl
  · rw [map_neg, neg_inj, neg_neg, neg_eq_iff_eq_neg]

theorem orbit_symm {β γ : X} {a : W} (h : β = ρ (q a) γ ∨ β = -ρ (q a) γ) :
    γ = ρ (q a⁻¹) β ∨ γ = -ρ (q a⁻¹) β := by
  rw [map_inv]
  rcases h with rfl | rfl
  · exact Or.inl (ρ.inv_self_apply _ _).symm
  · right
    rw [map_neg, neg_neg, ρ.inv_self_apply]

theorem orbit_comp {β γ δ : X} {a b : W} (h₁ : β = ρ (q a) γ ∨ β = -ρ (q a) γ)
    (h₂ : δ = ρ (q b) β ∨ δ = -ρ (q b) β) : δ = ρ (q (b * a)) γ ∨ δ = -ρ (q (b * a)) γ := by
  rw [map_mul, map_mul, Module.End.mul_apply]
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr (map_neg _ _)
  · left
    rw [map_neg, neg_neg]

open Classical in
/-- For `α' = ±σ_g α`: `χ_{α'}(g x g⁻¹) = χ_α(x)^{±1}` on `W_{+α}`. -/
theorem chi_conj_pm {R : Finset X} {χ : X → W → ℂˣ} (hχ : IsWeilChiDatum q ρ R χ)
    (hR : ∀ w, ∀ β ∈ R, ρ (q w) β ∈ R) {α α' : X} (hα : α ∈ R) {g : W}
    (hg : α' = ρ (q g) α ∨ α' = -ρ (q g) α) {x : W} (hx : x ∈ plusStabilizer q ρ α) :
    χ α' (g * x * g⁻¹) = if α' = ρ (q g) α then χ α x else (χ α x)⁻¹ := by
  by_cases h : α' = ρ (q g) α
  · rw [ite_eq_left h, h]
    exact hχ.galois α hα g x hx
  · rw [ite_eq_right h]
    have hm : g * x * g⁻¹ ∈ plusStabilizer q ρ (ρ (q g) α) := by
      rw [mem_plus_conj (α := α) (g := g) (Or.inl rfl), conj_inv_conj]
      exact hx
    rw [hg.resolve_left h, hχ.neg _ (hR g α hα) _ hm, hχ.galois α hα g x hx]

open Classical in
theorem lam_conj {α α' : X} {g : W} (hg : α' = ρ (q g) α ∨ α' = -ρ (q g) α) (x : W) :
    ρ (q (g * x))⁻¹ α' = if α' = ρ (q g) α then ρ (q x)⁻¹ α else -ρ (q x)⁻¹ α := by
  have e : ∀ β, ρ (q (g * x))⁻¹ (ρ (q g) β) = ρ (q x)⁻¹ β := by
    intro β
    rw [map_mul, mul_inv_rev, map_mul, Module.End.mul_apply, ρ.inv_self_apply]
  by_cases h : α' = ρ (q g) α
  · rw [ite_eq_left h, h, e]
  · rw [ite_eq_right h, hg.resolve_left h, map_neg, e]

/-- Conjugation by `g` carries a transversal to a transversal. -/
theorem transversal_conj_gen {H H' : Subgroup W} {A A' S : Set W} (g : W)
    (hH : ∀ x, x ∈ H' ↔ g⁻¹ * x * g ∈ H) (hA : ∀ x, x ∈ A' ↔ g⁻¹ * x * g ∈ A)
    (hS : IsRightTransversalIn H A S) :
    IsRightTransversalIn H' A' ((fun x => g * x * g⁻¹) '' S) := by
  refine ⟨?_, fun a ha => ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    show g * s * g⁻¹ ∈ A'
    rw [hA, conj_inv_conj]
    exact hS.1 hs
  · obtain ⟨t, ⟨ht, hat⟩, huniq⟩ := hS.2 (g⁻¹ * a * g) ((hA a).1 ha)
    refine ⟨g * t * g⁻¹, ⟨⟨t, ht, rfl⟩, ?_⟩, ?_⟩
    · rw [hH, show g⁻¹ * (a * (g * t * g⁻¹)⁻¹) * g = g⁻¹ * a * g * t⁻¹ by group]
      exact hat
    · rintro _ ⟨⟨s, hs, rfl⟩, h⟩
      have h' := (hH (a * (g * s * g⁻¹)⁻¹)).1 h
      rw [show g⁻¹ * (a * (g * s * g⁻¹)⁻¹) * g = g⁻¹ * a * g * s⁻¹ by group] at h'
      show g * s * g⁻¹ = g * t * g⁻¹
      rw [huniq s ⟨hs, h'⟩]

theorem transversal_conj {α α' : X} {g : W} (hg : α' = ρ (q g) α ∨ α' = -ρ (q g) α)
    {v₀ v₁ : W}
    (htr : IsRightTransversalIn (plusStabilizer q ρ α) (pmStabilizer q ρ α) {v₀, v₁}) :
    IsRightTransversalIn (plusStabilizer q ρ α') (pmStabilizer q ρ α')
      {g * v₀ * g⁻¹, g * v₁ * g⁻¹} := by
  have h := transversal_conj_gen (A := (pmStabilizer q ρ α : Set W))
    (A' := (pmStabilizer q ρ α' : Set W)) g (mem_plus_conj hg) (mem_pm_conj hg) htr
  rwa [Set.image_pair] at h

variable {R : Finset X} {χ : X → W → ℂˣ}

open Classical in
/-- For `α' = ±σ_g α`, the section of LS (2.5) for `α'` and `g v₀ g⁻¹, g v₁ g⁻¹` is the
transport of the section for `α` and `v₀, v₁`, inverted when `α' = -σ_g α`. -/
theorem chiSection_conj (hχ : IsWeilChiDatum q ρ R χ) (hR : ∀ w, ∀ β ∈ R, ρ (q w) β ∈ R)
    {α α' : X} (hα : α ∈ R) {g : W} (hg : α' = ρ (q g) α ∨ α' = -ρ (q g) α) {v₀ v₁ : W}
    (htr : IsRightTransversalIn (plusStabilizer q ρ α) (pmStabilizer q ρ α) {v₀, v₁})
    (hv₀ : v₀ ∈ plusStabilizer q ρ α) {y : W} (hy : y ∈ pmStabilizer q ρ α) :
    chiSection q ρ χ α' (g * v₀ * g⁻¹) (g * v₁ * g⁻¹) (g * y * g⁻¹) =
      if α' = ρ (q g) α then chiSection q ρ χ α v₀ v₁ y
      else (chiSection q ρ χ α v₀ v₁ y)⁻¹ := by
  have htr' := transversal_conj hg htr
  have hv₀' : g * v₀ * g⁻¹ ∈ plusStabilizer q ρ α' := by
    rw [mem_plus_conj hg, conj_inv_conj]
    exact hv₀
  have hy' : g * y * g⁻¹ ∈ pmStabilizer q ρ α' := by
    rw [mem_pm_conj hg, conj_inv_conj]
    exact hy
  by_cases h : y ∈ plusStabilizer q ρ α
  · have h' : g * y * g⁻¹ ∈ plusStabilizer q ρ α' := by
      rw [mem_plus_conj hg, conj_inv_conj]
      exact h
    rw [chiSection_plus htr' hv₀' h', chiSection_plus htr hv₀ h,
      show g * v₀ * g⁻¹ * (g * y * g⁻¹) * (g * v₀ * g⁻¹)⁻¹ = g * (v₀ * y * v₀⁻¹) * g⁻¹ by group,
      chi_conj_pm hχ hR hα hg (mul_mem (mul_mem hv₀ h) (inv_mem hv₀))]
  · have h' : g * y * g⁻¹ ∉ plusStabilizer q ρ α' := by
      rw [mem_plus_conj hg, conj_inv_conj]
      exact h
    obtain ⟨m, -⟩ := minus_facts htr hv₀ hy h
    rw [chiSection_minus htr' hv₀' hy' h', chiSection_minus htr hv₀ hy h,
      show g * v₀ * g⁻¹ * (g * y * g⁻¹) * (g * v₁ * g⁻¹)⁻¹ = g * (v₀ * y * v₁⁻¹) * g⁻¹ by group,
      chi_conj_pm hχ hR hα hg m]

variable {Y : Type x} [AddCommGroup Y] (pair : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ)

theorem tensorPoint_conj (hχ : IsWeilChiDatum q ρ R χ) (hR : ∀ w, ∀ β ∈ R, ρ (q w) β ∈ R)
    {α α' : X} (hα : α ∈ R) {g : W} (hg : α' = ρ (q g) α ∨ α' = -ρ (q g) α) {v₀ v₁ : W}
    (htr : IsRightTransversalIn (plusStabilizer q ρ α) (pmStabilizer q ρ α) {v₀, v₁})
    (hv₀ : v₀ ∈ plusStabilizer q ρ α) {y : W} (hy : y ∈ pmStabilizer q ρ α) (x : W) :
    tensorPoint pair (chiSection q ρ χ α' (g * v₀ * g⁻¹) (g * v₁ * g⁻¹) (g * y * g⁻¹))
        (ρ (q (g * x))⁻¹ α') =
      tensorPoint pair (chiSection q ρ χ α v₀ v₁ y) (ρ (q x)⁻¹ α) := by
  rw [chiSection_conj hχ hR hα hg htr hv₀ hy, lam_conj hg]
  split_ifs
  · rfl
  · rw [tensorPoint_neg, inv_inv]

end Conj

section Transport

variable {W : Type u} [Group W] {Γ : Type v} [Group Γ] {q : W →* Γ}
  {X : Type w} [AddCommGroup X] {ρ : Representation ℤ Γ X}

/-- The twist `b = g⁻¹ t' t⁻¹`, where `t'` represents the coset `H' g t` in `S'`. -/
def twist (H' : Subgroup W) (S' : Set W) (g t : W) : W :=
  g⁻¹ * cosetRep H' S' (g * t) * t⁻¹

variable {H H' : Subgroup W} {S S' : Set W} {g : W}

theorem twist_mem (hH : ∀ x, x ∈ H' ↔ g⁻¹ * x * g ∈ H) (hS' : IsRightTransversalIn H' Set.univ S')
    (t : W) : twist H' S' g t ∈ H := by
  have h1 := (cosetRep_spec hS' (Set.mem_univ (g * t))).2
  rw [hH] at h1
  rw [twist, show g⁻¹ * cosetRep H' S' (g * t) * t⁻¹ =
    (g⁻¹ * (g * t * (cosetRep H' S' (g * t))⁻¹) * g)⁻¹ by group]
  exact inv_mem h1

theorem cosetRep_conj (hH : ∀ x, x ∈ H' ↔ g⁻¹ * x * g ∈ H)
    (hS : IsRightTransversalIn H Set.univ S) (hS' : IsRightTransversalIn H' Set.univ S') {t : W}
    (ht : t ∈ S) : cosetRep H S (g⁻¹ * cosetRep H' S' (g * t)) = t :=
  cosetRep_eq hS (Set.mem_univ _) ht (twist_mem hH hS' t)

theorem cosetRep_conj' (hH : ∀ x, x ∈ H' ↔ g⁻¹ * x * g ∈ H)
    (hS : IsRightTransversalIn H Set.univ S) (hS' : IsRightTransversalIn H' Set.univ S') {t : W}
    (ht : t ∈ S') : cosetRep H' S' (g * cosetRep H S (g⁻¹ * t)) = t := by
  have hH' : ∀ x, x ∈ H ↔ g⁻¹⁻¹ * x * g⁻¹ ∈ H' := by
    intro x
    rw [inv_inv, hH, conj_inv_conj]
  have h := cosetRep_conj hH' hS' hS ht
  rwa [inv_inv] at h

theorem cosetRep_conj_mul (hH : ∀ x, x ∈ H' ↔ g⁻¹ * x * g ∈ H)
    (hS : IsRightTransversalIn H Set.univ S) (hS' : IsRightTransversalIn H' Set.univ S')
    (t w : W) :
    cosetRep H' S' (cosetRep H' S' (g * t) * w) = cosetRep H' S' (g * cosetRep H S (t * w)) := by
  refine cosetRep_eq hS' (Set.mem_univ _) (cosetRep_mem hS' _) ?_
  have h1 := (cosetRep_spec hS' (Set.mem_univ (g * t))).2
  have h2 := (cosetRep_spec hS' (Set.mem_univ (g * cosetRep H S (t * w)))).2
  have h3 : g * cosetCocycle H S t w * g⁻¹ ∈ H' := by
    rw [hH, conj_inv_conj]
    exact cosetCocycle_mem hS t w
  have e : cosetRep H' S' (g * t) * w * (cosetRep H' S' (g * cosetRep H S (t * w)))⁻¹ =
      (g * t * (cosetRep H' S' (g * t))⁻¹)⁻¹ * (g * cosetCocycle H S t w * g⁻¹) *
        (g * cosetRep H S (t * w) * (cosetRep H' S' (g * cosetRep H S (t * w)))⁻¹) := by
    unfold cosetCocycle
    group
  rw [e]
  exact mul_mem (mul_mem (inv_mem h1) h3) h2

theorem cosetCocycle_conj (hH : ∀ x, x ∈ H' ↔ g⁻¹ * x * g ∈ H)
    (hS : IsRightTransversalIn H Set.univ S) (hS' : IsRightTransversalIn H' Set.univ S')
    (t w : W) :
    cosetCocycle H' S' (cosetRep H' S' (g * t)) w =
      g * (twist H' S' g t * cosetCocycle H S t w *
        (twist H' S' g (cosetRep H S (t * w)))⁻¹) * g⁻¹ := by
  rw [cosetCocycle, cosetRep_conj_mul hH hS hS', twist, twist, cosetCocycle]
  group

theorem conj_twist (H' : Subgroup W) (S' : Set W) (g t : W) :
    g * (twist H' S' g t * t) = cosetRep H' S' (g * t) := by
  rw [twist]
  group

end Transport

section TransportOrbit

variable {W : Type u} [Group W] {Γ : Type v} [Group Γ] {q : W →* Γ}
  {X : Type w} [AddCommGroup X] {ρ : Representation ℤ Γ X}
  {Y : Type x} [AddCommGroup Y] (pair : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ) {R : Finset X}
  {χ : X → W → ℂˣ} {g : W}

/-- LS §2.5, change of `α` within its orbit and of the representatives: the orbit cochain for
`α' = ±σ_g α`, the transversal `S'` and the conjugated `v₀, v₁` is a product over the old
transversal `S`, with the twists `b_t` of `twist`. -/
theorem orbitCochain_transport (hχ : IsWeilChiDatum q ρ R χ)
    (hR : ∀ w, ∀ β ∈ R, ρ (q w) β ∈ R) {α α' : X} (hα : α ∈ R)
    (hg : α' = ρ (q g) α ∨ α' = -ρ (q g) α) {S S' : Finset W}
    (hS : IsRightTransversalIn (pmStabilizer q ρ α) Set.univ (S : Set W))
    (hS' : IsRightTransversalIn (pmStabilizer q ρ α') Set.univ (S' : Set W)) {v₀ v₁ : W}
    (htr : IsRightTransversalIn (plusStabilizer q ρ α) (pmStabilizer q ρ α) {v₀, v₁})
    (hv₀ : v₀ ∈ plusStabilizer q ρ α) (w : W) :
    orbitCochain q ρ pair χ α' S' (g * v₀ * g⁻¹) (g * v₁ * g⁻¹) w =
      ∏ t ∈ S, tensorPoint pair (chiSection q ρ χ α v₀ v₁
          (twist (pmStabilizer q ρ α') S' g t * cosetCocycle (pmStabilizer q ρ α) S t w *
            (twist (pmStabilizer q ρ α') S' g (cosetRep (pmStabilizer q ρ α) S (t * w)))⁻¹))
        (ρ (q (twist (pmStabilizer q ρ α') S' g t * t))⁻¹ α) := by
  have hH : ∀ x, x ∈ pmStabilizer q ρ α' ↔ g⁻¹ * x * g ∈ pmStabilizer q ρ α := mem_pm_conj hg
  rw [orbitCochain]
  symm
  refine Finset.prod_nbij' (fun t => cosetRep (pmStabilizer q ρ α') S' (g * t))
    (fun t => cosetRep (pmStabilizer q ρ α) S (g⁻¹ * t)) ?_ ?_ ?_ ?_ ?_
  · intro t _
    exact cosetRep_mem hS' _
  · intro t _
    exact cosetRep_mem hS _
  · intro t ht
    exact cosetRep_conj hH hS hS' ht
  · intro t ht
    exact cosetRep_conj' hH hS hS' ht
  · intro t _
    have hy : twist (pmStabilizer q ρ α') S' g t * cosetCocycle (pmStabilizer q ρ α) S t w *
        (twist (pmStabilizer q ρ α') S' g (cosetRep (pmStabilizer q ρ α) S (t * w)))⁻¹ ∈
          pmStabilizer q ρ α :=
      mul_mem (mul_mem (twist_mem hH hS' t) (cosetCocycle_mem hS t w))
        (inv_mem (twist_mem hH hS' _))
    rw [cosetCocycle_conj hH hS hS', ← conj_twist (pmStabilizer q ρ α') S' g t,
      tensorPoint_conj pair hχ hR hα hg htr hv₀ hy]

end TransportOrbit

section Twist

variable {W : Type u} [Group W] {Γ : Type v} [Group Γ] {X : Type w} [AddCommGroup X]

/-- The exponent of the sign `(-1)` in `chiSection_factor`. -/
def factorExp (K : Subgroup W) (x y z : W) : ℕ :=
  ind (x ∉ K ∧ ¬(y ∈ K ↔ z ∈ K)) + ind (y ∉ K ∧ z ∉ K) + ind (z ∉ K)

open Classical in
/-- `s(z)` for `z ∈ W_{+α}` and `s(z)⁻¹` otherwise, for the section `s` of LS (2.5). -/
def signedSection (q : W →* Γ) (ρ : Representation ℤ Γ X) (χ : X → W → ℂˣ) (α : X)
    (v₀ v₁ z : W) : ℂˣ :=
  if z ∈ plusStabilizer q ρ α then chiSection q ρ χ α v₀ v₁ z
  else (chiSection q ρ χ α v₀ v₁ z)⁻¹

variable {q : W →* Γ} {ρ : Representation ℤ Γ X} {R : Finset X} {χ : X → W → ℂˣ} {α : X}
  {v₀ v₁ : W}

open Classical in
/-- `s(z⁻¹) = s(z)⁻¹` on `W_{+α}` and `s(z⁻¹) = -s(z)` on `W_{±α} \ W_{+α}`. -/
theorem chiSection_inv (hχ : IsWeilChiDatum q ρ R χ) (hα : α ∈ R)
    (htr : IsRightTransversalIn (plusStabilizer q ρ α) (pmStabilizer q ρ α) {v₀, v₁})
    (hv₀ : v₀ ∈ plusStabilizer q ρ α) {z : W} (hz : z ∈ pmStabilizer q ρ α) :
    chiSection q ρ χ α v₀ v₁ z⁻¹ =
      if z ∈ plusStabilizer q ρ α then (chiSection q ρ χ α v₀ v₁ z)⁻¹
      else -chiSection q ρ χ α v₀ v₁ z := by
  have h := chiSection_mul hχ hα htr hv₀ hz (inv_mem hz)
  rw [mul_inv_cancel z, chiSection_one hχ hα htr hv₀] at h
  by_cases h1 : z ∈ plusStabilizer q ρ α
  · rw [ite_eq_left h1, ite_eq_right (fun hc => hc.1 h1), mul_one] at h
    rw [ite_eq_left h1]
    exact eq_inv_of_mul_eq_one_right h.symm
  · have h2 : z⁻¹ ∉ plusStabilizer q ρ α := fun h2 => h1 (by simpa using inv_mem h2)
    rw [ite_eq_right h1, ite_eq_left ⟨h1, h2⟩] at h
    rw [ite_eq_right h1]
    rw [mul_neg_one, eq_comm, neg_eq_iff_eq_neg, mul_inv_eq_iff_eq_mul, neg_one_mul] at h
    rw [h, neg_neg]

theorem mul_inv_mem_plus_iff {x y : W} (hx : x ∈ pmStabilizer q ρ α)
    (hy : y ∈ pmStabilizer q ρ α) :
    x * y⁻¹ ∈ plusStabilizer q ρ α ↔ (x ∈ plusStabilizer q ρ α ↔ y ∈ plusStabilizer q ρ α) := by
  constructor
  · intro h
    constructor
    · intro hx'
      have h' := mul_mem (inv_mem h) hx'
      rwa [show (x * y⁻¹)⁻¹ * x = y by group] at h'
    · intro hy'
      have h' := mul_mem h hy'
      rwa [show x * y⁻¹ * y = x by group] at h'
  · intro h
    by_cases hx' : x ∈ plusStabilizer q ρ α
    · exact mul_mem hx' (inv_mem (h.1 hx'))
    · have hy' : y ∉ plusStabilizer q ρ α := fun hy' => hx' (h.2 hy')
      exact mul_inv_mem_plus_of_flip q ρ (flip_of_not_plus q ρ hx hx')
        (flip_of_not_plus q ρ hy hy')

open Classical in
/-- The section of LS (2.5) on a product `x y z⁻¹` of elements of `W_{±α}`, up to a sign. -/
theorem chiSection_factor (hχ : IsWeilChiDatum q ρ R χ) (hα : α ∈ R)
    (htr : IsRightTransversalIn (plusStabilizer q ρ α) (pmStabilizer q ρ α) {v₀, v₁})
    (hv₀ : v₀ ∈ plusStabilizer q ρ α) {x y z : W} (hx : x ∈ pmStabilizer q ρ α)
    (hy : y ∈ pmStabilizer q ρ α) (hz : z ∈ pmStabilizer q ρ α) :
    (if x ∈ plusStabilizer q ρ α then chiSection q ρ χ α v₀ v₁ (x * y * z⁻¹)
      else (chiSection q ρ χ α v₀ v₁ (x * y * z⁻¹))⁻¹) =
      signedSection q ρ χ α v₀ v₁ x * chiSection q ρ χ α v₀ v₁ y *
        (if y ∈ plusStabilizer q ρ α then signedSection q ρ χ α v₀ v₁ z
          else (signedSection q ρ χ α v₀ v₁ z)⁻¹)⁻¹ *
        (-1) ^ factorExp (plusStabilizer q ρ α) x y z := by
  have hyz := mul_inv_mem_plus_iff hy hz
  have hz' : z⁻¹ ∈ plusStabilizer q ρ α ↔ z ∈ plusStabilizer q ρ α := inv_mem_iff
  have hA := (chiSection q ρ χ α v₀ v₁ x).ne_zero
  have hB := (chiSection q ρ χ α v₀ v₁ y).ne_zero
  have hC := (chiSection q ρ χ α v₀ v₁ z).ne_zero
  unfold signedSection factorExp
  rw [mul_assoc x, chiSection_mul hχ hα htr hv₀ hx (mul_mem hy (inv_mem hz)),
    chiSection_mul hχ hα htr hv₀ hy (inv_mem hz), chiSection_inv hχ hα htr hv₀ hz]
  simp only [hyz, hz']
  by_cases h1 : x ∈ plusStabilizer q ρ α <;> by_cases h2 : y ∈ plusStabilizer q ρ α <;>
    by_cases h3 : z ∈ plusStabilizer q ρ α <;>
    simp only [h1, h2, h3, ind, ↓reduceIte, not_true_eq_false, not_false_eq_true, and_true,
      and_false, iff_true, iff_false, Nat.add_zero, Nat.zero_add] <;>
    (apply Units.val_injective; push_cast; field_simp)

variable {Y : Type x} [AddCommGroup Y] (pair : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ)

theorem tensorPoint_pow_left (z : ℂˣ) (β : X) (n : ℕ) :
    tensorPoint pair (z ^ n) β = tensorPoint pair z β ^ n := by
  induction n with
  | zero => rw [pow_zero, T_pow_zero, tensorPoint_one_left]
  | succ n ih => rw [pow_succ, tensorPoint_mul_left, ih, ← T_pow_add, T_pow_one]

open Classical in
theorem tensorPoint_twist {x : W} (hx : x ∈ pmStabilizer q ρ α) (c : ℂˣ) (t : W) :
    tensorPoint pair c (ρ (q (x * t))⁻¹ α) =
      tensorPoint pair (if x ∈ plusStabilizer q ρ α then c else c⁻¹) (ρ (q t)⁻¹ α) := by
  have e : ρ (q (x * t))⁻¹ α = ρ (q t)⁻¹ (ρ (q x)⁻¹ α) := by
    rw [map_mul, mul_inv_rev, map_mul, Module.End.mul_apply]
  rw [e]
  by_cases h : x ∈ plusStabilizer q ρ α
  · rw [ite_eq_left h, inv_apply_of_mem_plus q ρ h]
  · rw [ite_eq_right h, inv_apply_of_not_plus q ρ hx h, map_neg, tensorPoint_neg]

variable (ρY : Representation ℤ Γ Y)

/-- LS §2.5, change of `α` within its orbit and of the representatives `S`: the orbit cochain
changes by the coboundary of `h = ∏_{t ∈ S} s(b_t)^{±1} ⊗ σ_t⁻¹ α` and by a product of signs. -/
theorem orbitCochain_change (hpair : ∀ σ x y, pair (ρ σ x) (ρY σ y) = pair x y)
    (hχ : IsWeilChiDatum q ρ R χ) (hR : ∀ w, ∀ β ∈ R, ρ (q w) β ∈ R) {α' : X} (hα : α ∈ R)
    {g : W} (hg : α' = ρ (q g) α ∨ α' = -ρ (q g) α) {S S' : Finset W}
    (hS : IsRightTransversalIn (pmStabilizer q ρ α) Set.univ (S : Set W))
    (hS' : IsRightTransversalIn (pmStabilizer q ρ α') Set.univ (S' : Set W))
    (htr : IsRightTransversalIn (plusStabilizer q ρ α) (pmStabilizer q ρ α) {v₀, v₁})
    (hv₀ : v₀ ∈ plusStabilizer q ρ α) (w : W) :
    orbitCochain q ρ pair χ α' S' (g * v₀ * g⁻¹) (g * v₁ * g⁻¹) w =
      (∏ t ∈ S, tensorPoint pair
          (signedSection q ρ χ α v₀ v₁ (twist (pmStabilizer q ρ α') S' g t)) (ρ (q t)⁻¹ α)) *
        orbitCochain q ρ pair χ α S v₀ v₁ w *
        (dualAct q ρY w (∏ t ∈ S, tensorPoint pair
          (signedSection q ρ χ α v₀ v₁ (twist (pmStabilizer q ρ α') S' g t)) (ρ (q t)⁻¹ α)))⁻¹ *
        ∏ t ∈ S, tensorPoint pair ((-1) ^ factorExp (plusStabilizer q ρ α)
            (twist (pmStabilizer q ρ α') S' g t) (cosetCocycle (pmStabilizer q ρ α) S t w)
            (twist (pmStabilizer q ρ α') S' g (cosetRep (pmStabilizer q ρ α) S (t * w))))
          (ρ (q t)⁻¹ α) := by
  have hH : ∀ x, x ∈ pmStabilizer q ρ α' ↔ g⁻¹ * x * g ∈ pmStabilizer q ρ α := mem_pm_conj hg
  rw [orbitCochain_transport pair hχ hR hα hg hS hS' htr hv₀,
    dualAct_orbitProd ρY pair hpair hS, T_prod_inv, orbitCochain,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [tensorPoint_twist pair (twist_mem hH hS' t), ← tensorPoint_inv_left,
    ← tensorPoint_mul_left, ← tensorPoint_mul_left, ← tensorPoint_mul_left]
  congr 1
  exact chiSection_factor hχ hα htr hv₀ (twist_mem hH hS' t) (cosetCocycle_mem hS t w)
    (twist_mem hH hS' _)

end Twist

section Signs

/-- The parity identity behind the change of `Λ` and `S`, checked on all `2⁶` truth values of
`P = p(λ)`, `P₂ = p(λ₂)`, `U`, `E`, `B`, `B₂`; the other variables are expressed through these
by the hypotheses. -/
theorem parity_change (P P' P₂ a a' c c' d d' e e' f f' U E B B₂ : Prop) [Decidable E]
    (hP' : P' ↔ ¬P) (ha : a ↔ (U ↔ P₂)) (ha' : a' ↔ ¬(U ↔ P₂)) (hc : c ↔ (E ↔ B))
    (hc' : c' ↔ ¬(E ↔ B)) (hd : d ↔ (U ↔ (E ↔ B₂))) (hd' : d' ↔ ¬(U ↔ (E ↔ B₂)))
    (he : e) (he' : ¬e') (hf : f ↔ U) (hf' : f' ↔ ¬U) :
    (ind (signCond P a c d) + ind (signCond P' a' c' d') +
        (ind (¬B ∧ ¬(U ↔ B₂)) + ind (¬U ∧ ¬B₂) + ind (¬B₂))) % 2 =
      (ind (if E then P ∧ ¬B else P ∨ ¬B) +
          (ind (signCond P a e f) + ind (signCond P' a' e' f')) +
        ind (if E then P₂ ∧ ¬B₂ else P₂ ∨ ¬B₂)) % 2 := by
  obtain rfl := propext hP'
  obtain rfl := propext ha
  obtain rfl := propext ha'
  obtain rfl := propext hc
  obtain rfl := propext hc'
  obtain rfl := propext hd
  obtain rfl := propext hd'
  obtain rfl := eq_true he
  obtain rfl := eq_false he'
  obtain rfl := propext hf.symm
  obtain rfl := propext hf'
  by_cases h1 : P <;> by_cases h2 : P₂ <;> by_cases h3 : U <;> by_cases h4 : E <;>
    by_cases h5 : B <;> by_cases h6 : B₂ <;> simp [signCond, ind, h1, h2, h3, h4, h5, h6]

theorem neg_one_pow_congr {m n : ℕ} (h : m % 2 = n % 2) : (-1 : ℂˣ) ^ m = (-1) ^ n := by
  rw [pow_eq_pow_mod m neg_one_sq, pow_eq_pow_mod n neg_one_sq, h]

theorem neg_one_pow_inv (n : ℕ) : ((-1 : ℂˣ) ^ n)⁻¹ = (-1) ^ n := by
  rw [← inv_pow, inv_neg_one]

variable {W : Type u} [Group W] {Γ : Type v} [Group Γ] {q : W →* Γ}
  {X : Type w} [AddCommGroup X] {ρ : Representation ℤ Γ X} {R : Finset X}
  {Λ : Finset X} {S : X → Finset W} {v₀ v₁ : X → W}

open Classical in
theorem gauge_ite {p : X → Prop} {x : X} (hp : p (-x) ↔ ¬ p x) (U : Prop) :
    p (if U then x else -x) ↔ (U ↔ p x) := by
  by_cases h : U <;> simp [h, hp]

open Classical in
theorem lam_twist {α : X} {x : W} (hx : x ∈ pmStabilizer q ρ α) (t : W) :
    ρ (q (x * t))⁻¹ α =
      if x ∈ plusStabilizer q ρ α then ρ (q t)⁻¹ α else -ρ (q t)⁻¹ α := by
  rw [map_mul, mul_inv_rev, map_mul, Module.End.mul_apply]
  by_cases h : x ∈ plusStabilizer q ρ α
  · rw [ite_eq_left h, inv_apply_of_mem_plus q ρ h]
  · rw [ite_eq_right h, inv_apply_of_not_plus q ρ hx h, map_neg]

open Classical in
/-- With `t w = u t₂`: `σ_w⁻¹ σ_t⁻¹ α = ±σ_{t₂}⁻¹ α`, the sign `+` exactly when `u ∈ W_{+α}`. -/
theorem act_inv_lam {α : X} {S₀ : Finset W}
    (hS : IsRightTransversalIn (pmStabilizer q ρ α) Set.univ (S₀ : Set W)) (t w : W) :
    ρ (q w)⁻¹ (ρ (q t)⁻¹ α) =
      if cosetCocycle (pmStabilizer q ρ α) S₀ t w ∈ plusStabilizer q ρ α then
        ρ (q (cosetRep (pmStabilizer q ρ α) S₀ (t * w)))⁻¹ α
      else -ρ (q (cosetRep (pmStabilizer q ρ α) S₀ (t * w)))⁻¹ α := by
  rw [act_inv_rep q ρ (pmStabilizer q ρ α) S₀ α t w]
  by_cases h : cosetCocycle (pmStabilizer q ρ α) S₀ t w ∈ plusStabilizer q ρ α
  · rw [ite_eq_left h, inv_apply_of_mem_plus q ρ h]
  · rw [ite_eq_right h, inv_apply_of_not_plus q ρ (cosetCocycle_mem hS t w) h, map_neg]

/-- Reindexing a product over `Λ` by the map `A : Λ' → Λ` sending `α'` to the element of `Λ`
in its pair of orbits. -/
theorem prod_reindex {M : Type*} [CommMonoid M] {Λ' : Finset X} {S' : X → Finset W}
    {v₀' v₁' : X → W} (hc : IsChiChoice q ρ R Λ S v₀ v₁) (hc' : IsChiChoice q ρ R Λ' S' v₀' v₁')
    {A : X → X} {G : X → W}
    (hA : ∀ α' ∈ Λ', A α' ∈ Λ ∧ (α' = ρ (q (G α')) (A α') ∨ α' = -ρ (q (G α')) (A α')))
    (K : X → M) : ∏ α ∈ Λ, K α = ∏ α' ∈ Λ', K (A α') := by
  symm
  refine Finset.prod_nbij A (fun α' h => (hA α' h).1) ?_ ?_ (fun _ _ => rfl)
  · intro α₁ h₁ α₂ h₂ h
    have e₁ := (hA α₁ h₁).2
    have e₂ := (hA α₂ h₂).2
    rw [h] at e₁
    exact orbit_eq hc' h₁ h₂ (orbit_comp (orbit_symm e₁) e₂)
  · intro α hα
    obtain ⟨α', ⟨hα', w, hw⟩, -⟩ := hc'.orbit α (hc.subset hα)
    exact ⟨α', hα', orbit_eq hc (hA α' hα').1 hα (orbit_comp (hA α' hα').2 hw)⟩

/-- The exponent of `s_{p₁/p₂}(σ)` at `β`. -/
def gaugeExp (ρ : Representation ℤ Γ X) (p₁ p₂ : X → Prop) (σ : Γ) (β : X) : ℕ :=
  ind (signCond (p₁ β) (p₁ (ρ σ⁻¹ β)) (p₂ β) (p₂ (ρ σ⁻¹ β)))

open Classical in
/-- The exponent of the sign part of the coboundary in the change of `Λ` and `S`. -/
def twistSignExp (q : W →* Γ) (ρ : Representation ℤ Γ X) (p : X → Prop) (α α' : X) (g : W)
    (S' : Finset W) (t : W) : ℕ :=
  ind (if α' = ρ (q g) α then
      p (ρ (q t)⁻¹ α) ∧ twist (pmStabilizer q ρ α') S' g t ∉ plusStabilizer q ρ α
    else p (ρ (q t)⁻¹ α) ∨ twist (pmStabilizer q ρ α') S' g t ∉ plusStabilizer q ρ α)

open Classical in
/-- `p₀'(σ_t⁻¹ α) = 1` exactly when the twist `b_t` fixes `α` or `α' = -σ_g α`, but not both. -/
theorem choiceGauge_lam' {Λ' : Finset X} {S' : X → Finset W} {v₀' v₁' : X → W}
    (hc' : IsChiChoice q ρ R Λ' S' v₀' v₁') (hne : ∀ α ∈ R, -α ≠ α)
    (hR : ∀ w, ∀ β ∈ R, ρ (q w) β ∈ R) (hneg : ∀ β ∈ R, -β ∈ R) {α : X} (hα : α ∈ R)
    {α' : X} (hα' : α' ∈ Λ') {g : W} (hg : α' = ρ (q g) α ∨ α' = -ρ (q g) α) (t : W) :
    choiceGauge q ρ Λ' S' (ρ (q t)⁻¹ α) ↔
      (α' = ρ (q g) α ↔ twist (pmStabilizer q ρ α') (S' α') g t ∈ plusStabilizer q ρ α) := by
  have hp₀' := choiceGauge_neg hc' hne
  have hS' := hc'.transversal α' hα'
  have hb := twist_mem (mem_pm_conj hg) hS' t
  have hlam : ρ (q t)⁻¹ α ∈ R := by
    rw [← map_inv]
    exact hR t⁻¹ α hα
  have hμ : (if twist (pmStabilizer q ρ α') (S' α') g t ∈ plusStabilizer q ρ α then
      ρ (q t)⁻¹ α else -ρ (q t)⁻¹ α) ∈ R := by
    split_ifs
    · exact hlam
    · exact hneg _ hlam
  have h1 : choiceGauge q ρ Λ' S'
      (ρ (q (cosetRep (pmStabilizer q ρ α') (S' α') (g * t)))⁻¹ α') :=
    ⟨α', hα', _, cosetRep_mem hS' _, rfl⟩
  rw [← conj_twist, lam_conj hg, lam_twist hb, gauge_ite (hp₀' _ hμ),
    gauge_ite (hp₀' _ hlam)] at h1
  tauto

variable {Y : Type x} [AddCommGroup Y] (pair : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ)

open Classical in
/-- A product of signs over `R` in orbit form: `∏_{β ∈ R} ((-1) ⊗ β)^{e(β)}` is the product over
`α ∈ Λ`, `t ∈ S α` of `(-1)^{e(λ) + e(-λ)} ⊗ λ`, `λ = σ_t⁻¹ α`. -/
theorem sgnProd_orbit (hR : ∀ w, ∀ β ∈ R, ρ (q w) β ∈ R) (hneg : ∀ β ∈ R, -β ∈ R)
    (hc : IsChiChoice q ρ R Λ S v₀ v₁) (hne : ∀ α ∈ R, -α ≠ α) (e : X → ℕ) :
    sgnProd pair R e = ∏ α ∈ Λ, ∏ t ∈ S α,
      tensorPoint pair ((-1) ^ (e (ρ (q t)⁻¹ α) + e (-ρ (q t)⁻¹ α))) (ρ (q t)⁻¹ α) := by
  have hp₀ := choiceGauge_neg hc hne
  have key : sgnProd pair R e = sgnProd pair R (fun β =>
      if choiceGauge q ρ Λ S β then e β + e (-β) else 0) := by
    apply sgnProd_eq_of_parity pair R (choiceGauge q ρ Λ S) hneg hp₀
    intro β hβ
    by_cases h : choiceGauge q ρ Λ S β
    · have h' : ¬ choiceGauge q ρ Λ S (-β) := fun h' => (hp₀ β hβ).1 h' h
      simp only [h, h', ↓reduceIte, Nat.add_zero]
    · have h' : choiceGauge q ρ Λ S (-β) := (hp₀ β hβ).2 h
      simp only [h, h', ↓reduceIte, neg_neg, Nat.zero_add]
      rw [Nat.add_comm]
  rw [key, sgnProd, ← Finset.prod_filter_mul_prod_filter_not R (choiceGauge q ρ Λ S)]
  have hrest : ∏ β ∈ R with ¬ choiceGauge q ρ Λ S β, tensorPoint pair (-1) β ^
      (if choiceGauge q ρ Λ S β then e β + e (-β) else 0) = 1 := by
    refine Finset.prod_eq_one fun β hβ => ?_
    rw [ite_eq_right (Finset.mem_filter.1 hβ).2, T_pow_zero]
  rw [hrest, T_mul_one, Finset.prod_sigma']
  symm
  refine Finset.prod_nbij (fun x => ρ (q x.2)⁻¹ x.1) ?_ ?_ ?_ ?_
  · rintro ⟨α, t⟩ hx
    rw [Finset.mem_sigma] at hx
    rw [Finset.mem_filter]
    exact ⟨lam_mem hR hc hx.1 t, α, hx.1, t, hx.2, rfl⟩
  · rintro ⟨α, t⟩ hx ⟨α₁, t₁⟩ hx₁ h
    rw [Finset.mem_coe, Finset.mem_sigma] at hx hx₁
    obtain ⟨rfl, rfl⟩ := lam_inj hc hx.1 hx₁.1 hx.2 hx₁.2 h
    rfl
  · intro β hβ
    rw [Finset.mem_coe, Finset.mem_filter] at hβ
    obtain ⟨-, α, hα, t, ht, rfl⟩ := hβ
    exact ⟨⟨α, t⟩, by rw [Finset.mem_coe, Finset.mem_sigma]; exact ⟨hα, ht⟩, rfl⟩
  · rintro ⟨α, t⟩ hx
    rw [Finset.mem_sigma] at hx
    have hp : choiceGauge q ρ Λ S (ρ (q t)⁻¹ α) := ⟨α, hx.1, t, hx.2, rfl⟩
    simp only [hp, ↓reduceIte, tensorPoint_pow_left]

theorem gaugeSign_orbit (hR : ∀ w, ∀ β ∈ R, ρ (q w) β ∈ R) (hneg : ∀ β ∈ R, -β ∈ R)
    (hc : IsChiChoice q ρ R Λ S v₀ v₁) (hne : ∀ α ∈ R, -α ≠ α) (p₁ p₂ : X → Prop) (σ : Γ) :
    gaugeSign ρ pair R p₁ p₂ σ = ∏ α ∈ Λ, ∏ t ∈ S α,
      tensorPoint pair ((-1) ^ (gaugeExp ρ p₁ p₂ σ (ρ (q t)⁻¹ α) +
        gaugeExp ρ p₁ p₂ σ (-ρ (q t)⁻¹ α))) (ρ (q t)⁻¹ α) := by
  rw [gaugeSign_eq_sgnProd]
  exact sgnProd_orbit pair hR hneg hc hne _

variable (ρY : Representation ℤ Γ Y)

open Classical in
/-- LS §2.5, the signs in the change of `Λ` and `S` for one orbit: the change of the gauge
`p₀ ↦ p₀'` together with the signs of `orbitCochain_change` is the coboundary of the sign
product `H₁ = ∏_t (-1)^{F(t)} ⊗ σ_t⁻¹ α` (`twistSignExp`). -/
theorem orbit_signs_change (hpair : ∀ σ x y, pair (ρ σ x) (ρY σ y) = pair x y)
    (hR : ∀ w, ∀ β ∈ R, ρ (q w) β ∈ R) (hneg : ∀ β ∈ R, -β ∈ R)
    {Λ' : Finset X} {S' : X → Finset W} {v₀' v₁' : X → W}
    (hc : IsChiChoice q ρ R Λ S v₀ v₁) (hc' : IsChiChoice q ρ R Λ' S' v₀' v₁')
    (hne : ∀ α ∈ R, -α ≠ α) {p : X → Prop} (hp : ∀ β ∈ R, p (-β) ↔ ¬ p β)
    {α α' : X} (hα : α ∈ Λ) (hα' : α' ∈ Λ') {g : W} (hg : α' = ρ (q g) α ∨ α' = -ρ (q g) α)
    (w : W) :
    (∏ t ∈ S α, tensorPoint pair
        ((-1) ^ (gaugeExp ρ p (choiceGauge q ρ Λ' S') (q w) (ρ (q t)⁻¹ α) +
          gaugeExp ρ p (choiceGauge q ρ Λ' S') (q w) (-ρ (q t)⁻¹ α))) (ρ (q t)⁻¹ α)) *
      (∏ t ∈ S α, tensorPoint pair ((-1) ^ factorExp (plusStabilizer q ρ α)
        (twist (pmStabilizer q ρ α') (S' α') g t) (cosetCocycle (pmStabilizer q ρ α) (S α) t w)
        (twist (pmStabilizer q ρ α') (S' α') g (cosetRep (pmStabilizer q ρ α) (S α) (t * w))))
        (ρ (q t)⁻¹ α)) =
    (∏ t ∈ S α, tensorPoint pair ((-1) ^ twistSignExp q ρ p α α' g (S' α') t) (ρ (q t)⁻¹ α)) *
      (∏ t ∈ S α, tensorPoint pair
        ((-1) ^ (gaugeExp ρ p (choiceGauge q ρ Λ S) (q w) (ρ (q t)⁻¹ α) +
          gaugeExp ρ p (choiceGauge q ρ Λ S) (q w) (-ρ (q t)⁻¹ α))) (ρ (q t)⁻¹ α)) *
      (dualAct q ρY w (∏ t ∈ S α, tensorPoint pair
        ((-1) ^ twistSignExp q ρ p α α' g (S' α') t) (ρ (q t)⁻¹ α)))⁻¹ := by
  have hS := hc.transversal α hα
  have hp₀ := choiceGauge_neg hc hne
  have hp₀' := choiceGauge_neg hc' hne
  have hαR := hc.subset hα
  rw [dualAct_orbitProd ρY pair hpair hS _ w, T_prod_inv, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t ht => ?_
  simp only [← tensorPoint_inv_left, ← tensorPoint_mul_left]
  congr 1
  have hite : ∀ (U : Prop) (k : ℕ),
      (if U then (-1 : ℂˣ) ^ k else ((-1) ^ k)⁻¹)⁻¹ = (-1) ^ k := by
    intro U k
    split_ifs
    · exact neg_one_pow_inv k
    · exact inv_inv _
  rw [hite, ← pow_add, ← pow_add, ← pow_add]
  apply neg_one_pow_congr
  have hlam : ρ (q t)⁻¹ α ∈ R := lam_mem hR hc hα t
  have ht₂ := cosetRep_mem hS (t * w)
  have hlam₂ : ρ (q (cosetRep (pmStabilizer q ρ α) (S α) (t * w)))⁻¹ α ∈ R := lam_mem hR hc hα _
  have hσ := act_inv_lam hS t w
  have hna : ρ (q w)⁻¹ (-ρ (q t)⁻¹ α) = -ρ (q w)⁻¹ (ρ (q t)⁻¹ α) := map_neg _ _
  have hmem : ρ (q w)⁻¹ (ρ (q t)⁻¹ α) ∈ R := by
    rw [← map_inv]
    exact hR w⁻¹ _ hlam
  have hplam₂ : choiceGauge q ρ Λ S (ρ (q (cosetRep (pmStabilizer q ρ α) (S α) (t * w)))⁻¹ α) :=
    ⟨α, hα, _, ht₂, rfl⟩
  have ha := (iff_of_eq (congrArg p hσ)).trans (gauge_ite (hp _ hlam₂) _)
  have ha' := (iff_of_eq (congrArg p hna)).trans ((hp _ hmem).trans (not_congr ha))
  have hc₁ := choiceGauge_lam' hc' hne hR hneg hαR hα' hg t
  have hc₂ := (hp₀' _ hlam).trans (not_congr hc₁)
  have hd := (iff_of_eq (congrArg (choiceGauge q ρ Λ' S') hσ)).trans
    ((gauge_ite (hp₀' _ hlam₂) _).trans
      (iff_congr Iff.rfl (choiceGauge_lam' hc' hne hR hneg hαR hα' hg _)))
  have hd' := (iff_of_eq (congrArg (choiceGauge q ρ Λ' S') hna)).trans
    ((hp₀' _ hmem).trans (not_congr hd))
  have he : choiceGauge q ρ Λ S (ρ (q t)⁻¹ α) := ⟨α, hα, t, ht, rfl⟩
  have he' := not_choiceGauge_neg hc hne hα ht
  have hf := (iff_of_eq (congrArg (choiceGauge q ρ Λ S) hσ)).trans
    ((gauge_ite (hp₀ _ hlam₂) _).trans
      (⟨fun h => h.2 hplam₂, fun hu => ⟨fun _ => hplam₂, fun _ => hu⟩⟩ :
        (_ ↔ choiceGauge q ρ Λ S _) ↔ _))
  have hf' := (iff_of_eq (congrArg (choiceGauge q ρ Λ S) hna)).trans
    ((hp₀ _ hmem).trans (not_congr hf))
  exact parity_change _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (hp _ hlam) ha ha' hc₁ hc₂ hd hd' he he'
    hf hf'

end Signs

section Assembly

variable {W : Type u} [Group W] {Γ : Type v} [Group Γ] {X : Type w} [AddCommGroup X]
  {Y : Type x} [AddCommGroup Y]

theorem comm_aux {M : Type*} [CommGroup M] (gs' hh o whh f h₁ gs wh₁ : M)
    (k : gs' * f = h₁ * gs * wh₁⁻¹) :
    gs' * (hh * o * whh⁻¹ * f) = hh * h₁ * (gs * o) * (whh * wh₁)⁻¹ := by
  calc gs' * (hh * o * whh⁻¹ * f) = (gs' * f) * (hh * o * whh⁻¹) := by ac_rfl
    _ = hh * h₁ * (gs * o) * (whh * wh₁)⁻¹ := by rw [k, mul_inv]; ac_rfl

/-- The factor of `gaugeSign_orbit` for one orbit: the signs `s_{p₁/p₂}(σ_w)` at the roots
`±σ_t⁻¹ α`, `t ∈ S₀`, written as `∏_t (-1)^{e(λ_t) + e(-λ_t)} ⊗ λ_t`. -/
def orbitGauge (q : W →* Γ) (ρ : Representation ℤ Γ X) (pair : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ)
    (p₁ p₂ : X → Prop) (α : X) (S₀ : Finset W) (w : W) : Multiplicative Y →* ℂˣ :=
  ∏ t ∈ S₀, tensorPoint pair ((-1) ^ (gaugeExp ρ p₁ p₂ (q w) (ρ (q t)⁻¹ α) +
    gaugeExp ρ p₁ p₂ (q w) (-ρ (q t)⁻¹ α))) (ρ (q t)⁻¹ α)

variable {q : W →* Γ} {ρ : Representation ℤ Γ X} {R : Finset X} {χ : X → W → ℂˣ}
  {Λ : Finset X} {S : X → Finset W} {v₀ v₁ : X → W}
  (pair : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ) (ρY : Representation ℤ Γ Y)

/-- A product of pairs of cochains, each pair differing by a coboundary. -/
theorem IsCohom.prod {I : Type*} (s : Finset I) (f f' : I → W → Multiplicative Y →* ℂˣ)
    (h : ∀ i ∈ s, IsCohom q ρY (f i) (f' i)) :
    IsCohom q ρY (fun w => ∏ i ∈ s, f i w) (fun w => ∏ i ∈ s, f' i w) := by
  classical
  have key : ∀ i, ∃ a : Multiplicative Y →* ℂˣ, i ∈ s → ∀ w,
      f' i w = a * f i w * (dualAct q ρY w a)⁻¹ := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨a, ha⟩ := h i hi
      exact ⟨a, fun _ => ha⟩
    · exact ⟨1, fun h' => absurd h' hi⟩
  choose a ha using key
  exact ⟨∏ i ∈ s, a i, prod_cohom q ρY s f f' a ha⟩

theorem IsCohom.of_eq {r r' s s' : W → Multiplicative Y →* ℂˣ} (hr : ∀ w, r w = s w)
    (hr' : ∀ w, r' w = s' w) (h : IsCohom q ρY s s') : IsCohom q ρY r r' := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a, fun w => by rw [hr, hr', ha]⟩

theorem gaugeSign_orbitGauge (hR : ∀ w, ∀ β ∈ R, ρ (q w) β ∈ R) (hneg : ∀ β ∈ R, -β ∈ R)
    (hc : IsChiChoice q ρ R Λ S v₀ v₁) (hne : ∀ α ∈ R, -α ≠ α) (p₁ p₂ : X → Prop) (w : W) :
    gaugeSign ρ pair R p₁ p₂ (q w) = ∏ α ∈ Λ, orbitGauge q ρ pair p₁ p₂ α (S α) w :=
  gaugeSign_orbit pair hR hneg hc hne p₁ p₂ (q w)

/-- LS §2.5, change of `α` within `±O`, of `S α` and (by conjugation) of `v₀ α, v₁ α`, for one
pair of orbits: the orbit cochain together with its part of the gauge sign changes by the
coboundary of `h = (∏_t s(b_t)^{±1} ⊗ λ_t) · ∏_t (-1)^{F(t)} ⊗ λ_t`. -/
theorem orbit_cohom (hpair : ∀ σ x y, pair (ρ σ x) (ρY σ y) = pair x y)
    (hχ : IsWeilChiDatum q ρ R χ) (hR : ∀ w, ∀ β ∈ R, ρ (q w) β ∈ R) (hneg : ∀ β ∈ R, -β ∈ R)
    {Λ' : Finset X} {S' : X → Finset W} {v₀' v₁' : X → W}
    (hc : IsChiChoice q ρ R Λ S v₀ v₁) (hc' : IsChiChoice q ρ R Λ' S' v₀' v₁')
    (hne : ∀ α ∈ R, -α ≠ α) {p : X → Prop} (hp : ∀ β ∈ R, p (-β) ↔ ¬ p β)
    {α α' : X} (hα : α ∈ Λ) (hα' : α' ∈ Λ') {g : W} (hg : α' = ρ (q g) α ∨ α' = -ρ (q g) α) :
    IsCohom q ρY
      (fun w => orbitGauge q ρ pair p (choiceGauge q ρ Λ S) α (S α) w *
        orbitCochain q ρ pair χ α (S α) (v₀ α) (v₁ α) w)
      (fun w => orbitGauge q ρ pair p (choiceGauge q ρ Λ' S') α (S α) w *
        orbitCochain q ρ pair χ α' (S' α') (g * v₀ α * g⁻¹) (g * v₁ α * g⁻¹) w) := by
  refine ⟨(∏ t ∈ S α, tensorPoint pair
      (signedSection q ρ χ α (v₀ α) (v₁ α) (twist (pmStabilizer q ρ α') (S' α') g t))
      (ρ (q t)⁻¹ α)) *
    ∏ t ∈ S α, tensorPoint pair ((-1) ^ twistSignExp q ρ p α α' g (S' α') t) (ρ (q t)⁻¹ α),
    fun w => ?_⟩
  beta_reduce
  rw [orbitCochain_change pair ρY hpair hχ hR (hc.subset hα) hg (hc.transversal α hα)
    (hc'.transversal α' hα') (hc.pm_transversal α hα) (hc.v₀_mem α hα) w, dualAct_mul]
  refine comm_aux (M := Multiplicative Y →* ℂˣ) _ _ _ _ _ _ _ _ ?_
  exact orbit_signs_change pair ρY hpair hR hneg hc hc' hne hp hα hα' hg w

/-- LS §2.5, change of `Λ` and `S`: with `v₀', v₁'` the conjugates of `v₀, v₁` by the elements
`g` with `α' = ±σ_g α`, the cochain `r_p` changes by a coboundary. -/
theorem chiCochain_change (hpair : ∀ σ x y, pair (ρ σ x) (ρY σ y) = pair x y)
    (hχ : IsWeilChiDatum q ρ R χ) (hR : ∀ w, ∀ β ∈ R, ρ (q w) β ∈ R) (hneg : ∀ β ∈ R, -β ∈ R)
    {Λ' : Finset X} {S' : X → Finset W} {v₀' v₁' : X → W}
    (hc : IsChiChoice q ρ R Λ S v₀ v₁) (hc' : IsChiChoice q ρ R Λ' S' v₀' v₁')
    (hne : ∀ α ∈ R, -α ≠ α) {p : X → Prop} (hp : ∀ β ∈ R, p (-β) ↔ ¬ p β) :
    ∃ v₀'' v₁'' : X → W, IsChiChoice q ρ R Λ' S' v₀'' v₁'' ∧
      IsCohom q ρY (chiCochain q ρ pair R χ p Λ S v₀ v₁)
        (chiCochain q ρ pair R χ p Λ' S' v₀'' v₁'') := by
  have key : ∀ α', ∃ A : X, ∃ G : W,
      α' ∈ Λ' → A ∈ Λ ∧ (α' = ρ (q G) A ∨ α' = -ρ (q G) A) := by
    intro α'
    by_cases h : α' ∈ Λ'
    · obtain ⟨A, ⟨hA, G, hG⟩, -⟩ := hc.orbit α' (hc'.subset h)
      exact ⟨A, G, fun _ => ⟨hA, hG⟩⟩
    · exact ⟨α', 1, fun h' => absurd h' h⟩
  choose A G hAG using key
  refine ⟨fun α' => G α' * v₀ (A α') * (G α')⁻¹, fun α' => G α' * v₁ (A α') * (G α')⁻¹,
    ⟨hc'.subset, hc'.orbit, hc'.transversal, fun α' h => ?_, fun α' h =>
      transversal_conj (hAG α' h).2 (hc.pm_transversal _ (hAG α' h).1)⟩, ?_⟩
  · show G α' * v₀ (A α') * (G α')⁻¹ ∈ plusStabilizer q ρ α'
    rw [mem_plus_conj (hAG α' h).2, conj_inv_conj]
    exact hc.v₀_mem _ (hAG α' h).1
  · refine IsCohom.of_eq ρY (fun w => ?_) (fun w => ?_)
      (IsCohom.prod ρY Λ'
        (fun α' w => orbitGauge q ρ pair p (choiceGauge q ρ Λ S) (A α') (S (A α')) w *
          orbitCochain q ρ pair χ (A α') (S (A α')) (v₀ (A α')) (v₁ (A α')) w)
        (fun α' w => orbitGauge q ρ pair p (choiceGauge q ρ Λ' S') (A α') (S (A α')) w *
          orbitCochain q ρ pair χ α' (S' α') (G α' * v₀ (A α') * (G α')⁻¹)
            (G α' * v₁ (A α') * (G α')⁻¹) w)
        fun α' h => orbit_cohom pair ρY hpair hχ hR hneg hc hc' hne hp (hAG α' h).1 h
          (hAG α' h).2)
    · rw [chiCochain, gaugeSign_orbitGauge pair hR hneg hc hne, ← Finset.prod_mul_distrib,
        prod_reindex hc hc' hAG]
    · rw [chiCochain, gaugeSign_orbitGauge pair hR hneg hc hne, prod_reindex hc hc' hAG,
        ← Finset.prod_mul_distrib]

/-- **LS §2.5, p. 18.** The cochain `r_p` of χ-data at the gauge of a base changes by a
1-coboundary when the choices `(Λ, S, v₀, v₁)` change. -/
theorem chiChoiceChange : ChiChoiceChangeStatement.{u, v, w, x, y} := by
  intro W _ Γ _ q ι _ X _ Y _ P b ρX ρY χ Λ Λ' S S' v₀ v₁ v₀' v₁' hP hχ hc hc'
  have hR := weil_mem_pairingRootFinset P q hP
  have hneg := neg_mem_pairingRootFinset P
  have hp := basePositive_neg_iff P b
  have hne : ∀ α ∈ pairingRootFinset P, -α ≠ α := fun α hα h => by
    have h' := hp α hα
    rw [h] at h'
    exact iff_not_self h'
  obtain ⟨v₀'', v₁'', hc'', h₁⟩ :=
    chiCochain_change P.toLinearMap ρY hP.pairing hχ hR hneg hc hc' hne hp
  exact IsCohom.trans q ρY h₁ (chiCochain_vchange ρY P.toLinearMap hP.pairing hχ hc'' hc' _)

end Assembly

end ChiChoiceChange

end Langlands.Endoscopy.TransferFactor
