import Langlands.Endoscopy.TransferFactor.ChiCochainCoboundary

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.TransferFactor

open Multiplicative

universe u v w x

namespace ChiCochainCoboundary

section CharGroup

variable {Y : Type x} [AddCommGroup Y]

/-! Group identities in `T̂ = Hom(Y, ℂ^×)`. They are stated here, with the instances that the
statements of this file elaborate to, because the generic lemmas about inverses and powers do not
rewrite there (the monoid structures on `ℂˣ` reached through `CommRing ℂ` and through
`Semiring ℂ` agree only up to unfolding). -/

theorem T_mul_inv (a b : Multiplicative Y →* ℂˣ) : (a * b)⁻¹ = a⁻¹ * b⁻¹ := mul_inv a b

theorem T_prod_inv {I : Type*} (s : Finset I) (f : I → Multiplicative Y →* ℂˣ) :
    (∏ i ∈ s, f i)⁻¹ = ∏ i ∈ s, (f i)⁻¹ :=
  (Finset.prod_inv_distrib f).symm

theorem T_inv_pow (a : Multiplicative Y →* ℂˣ) (n : ℕ) : (a ^ n)⁻¹ = a⁻¹ ^ n :=
  (inv_pow a n).symm

theorem T_pow_add (a : Multiplicative Y →* ℂˣ) (m n : ℕ) : a ^ m * a ^ n = a ^ (m + n) :=
  (pow_add a m n).symm

theorem T_pow_one (a : Multiplicative Y →* ℂˣ) : a ^ 1 = a := pow_one a

theorem T_mul_one (a : Multiplicative Y →* ℂˣ) : a * 1 = a := mul_one a

theorem T_pow_zero (a : Multiplicative Y →* ℂˣ) : a ^ 0 = 1 := pow_zero a

theorem T_inv_mul_cancel_right (a b : Multiplicative Y →* ℂˣ) : a * b⁻¹ * b = a :=
  inv_mul_cancel_right a b

theorem T_mul_inv_cancel_left (a b : Multiplicative Y →* ℂˣ) : a * (a⁻¹ * b) = b :=
  mul_inv_cancel_left a b

end CharGroup

section Points

variable {X : Type w} [AddCommGroup X] {Y : Type x} [AddCommGroup Y]
  (pair : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ)

theorem tensorPoint_apply (z : ℂˣ) (α : X) (y : Multiplicative Y) :
    tensorPoint pair z α y = z ^ pair α (toAdd y) := by
  simp [tensorPoint]

theorem tensorPoint_mul_left (z z' : ℂˣ) (α : X) :
    tensorPoint pair (z * z') α = tensorPoint pair z α * tensorPoint pair z' α :=
  MonoidHom.ext fun y => by simp [tensorPoint_apply, mul_zpow]

theorem tensorPoint_one_left (α : X) : tensorPoint pair 1 α = 1 :=
  MonoidHom.ext fun y => by simp [tensorPoint_apply]

theorem tensorPoint_inv_left (z : ℂˣ) (α : X) :
    tensorPoint pair z⁻¹ α = (tensorPoint pair z α)⁻¹ :=
  MonoidHom.ext fun y => by simp [tensorPoint_apply]

theorem tensorPoint_neg (z : ℂˣ) (α : X) :
    tensorPoint pair z (-α) = tensorPoint pair z⁻¹ α :=
  MonoidHom.ext fun y => by simp [tensorPoint_apply, zpow_neg]

theorem sign_neg (α : X) : tensorPoint pair (-1) (-α) = tensorPoint pair (-1) α := by
  rw [tensorPoint_neg, inv_neg_one]

theorem sign_mul_self (α : X) :
    tensorPoint pair (-1) α * tensorPoint pair (-1) α = 1 := by
  rw [← tensorPoint_mul_left, neg_one_mul, neg_neg, tensorPoint_one_left]

theorem sign_inv (α : X) : (tensorPoint pair (-1) α)⁻¹ = tensorPoint pair (-1) α := by
  rw [← tensorPoint_inv_left, inv_neg_one]

theorem sign_pow_mod (α : X) (n : ℕ) :
    tensorPoint pair (-1) α ^ n = tensorPoint pair (-1) α ^ (n % 2) := by
  have h : tensorPoint pair (-1) α ^ 2 = 1 := by rw [sq, sign_mul_self]
  rw [pow_eq_pow_mod n h]

end Points

section Act

variable {W : Type u} [Group W] {Γ : Type v} [Group Γ] (q : W →* Γ)
  {X : Type w} [AddCommGroup X] (ρX : Representation ℤ Γ X)
  {Y : Type x} [AddCommGroup Y] (ρY : Representation ℤ Γ Y) (pair : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ)

/-- The action `t ↦ w(t)` of `w ∈ W` on `T̂ = Hom(Y, ℂ^×)`, as a monoid homomorphism. -/
def dualActHom (w : W) : (Multiplicative Y →* ℂˣ) →* (Multiplicative Y →* ℂˣ) where
  toFun := dualAct q ρY w
  map_one' := rfl
  map_mul' _ _ := rfl

theorem dualActHom_apply (w : W) (t : Multiplicative Y →* ℂˣ) :
    dualActHom q ρY w t = dualAct q ρY w t := rfl

theorem dualAct_tensorPoint
    (hpair : ∀ σ x y, pair (ρX σ x) (ρY σ y) = pair x y) (w : W) (z : ℂˣ) (β : X) :
    dualAct q ρY w (tensorPoint pair z β) = tensorPoint pair z (ρX (q w) β) := by
  refine MonoidHom.ext fun y => ?_
  have h := hpair (q w) β (ρY (q w)⁻¹ (toAdd y))
  rw [Representation.self_inv_apply] at h
  simp only [dualAct, MonoidHom.coe_comp, Function.comp_apply, tensorPoint_apply]
  rw [h]
  rfl

/-- The coboundary `(∂f)(v, w) = f(v) · v(f(w)) · f(vw)⁻¹` of a 1-cochain of `W` in `T̂`. -/
def cobdry (f : W → Multiplicative Y →* ℂˣ) (v w : W) : Multiplicative Y →* ℂˣ :=
  f v * dualAct q ρY v (f w) * (f (v * w))⁻¹

theorem dualAct_mul (w : W) (a b : Multiplicative Y →* ℂˣ) :
    dualAct q ρY w (a * b) = dualAct q ρY w a * dualAct q ρY w b := rfl

theorem dualAct_pow (w : W) (a : Multiplicative Y →* ℂˣ) (n : ℕ) :
    dualAct q ρY w (a ^ n) = dualAct q ρY w a ^ n :=
  map_pow (dualActHom q ρY w) a n

theorem dualAct_prod {I : Type*} (w : W) (s : Finset I) (f : I → Multiplicative Y →* ℂˣ) :
    dualAct q ρY w (∏ i ∈ s, f i) = ∏ i ∈ s, dualAct q ρY w (f i) :=
  map_prod (dualActHom q ρY w) f s

theorem cobdry_mul (f g : W → Multiplicative Y →* ℂˣ) (v w : W) :
    cobdry q ρY (fun w => f w * g w) v w = cobdry q ρY f v w * cobdry q ρY g v w := by
  simp only [cobdry, dualAct_mul, T_mul_inv]
  rw [mul_mul_mul_comm (f v) (g v), mul_mul_mul_comm (f v * _)]

theorem cobdry_prod {I : Type*} (s : Finset I) (f : I → W → Multiplicative Y →* ℂˣ) (v w : W) :
    cobdry q ρY (fun w => ∏ i ∈ s, f i w) v w = ∏ i ∈ s, cobdry q ρY (f i) v w := by
  simp only [cobdry, dualAct_prod, T_prod_inv, ← Finset.prod_mul_distrib]

end Act

section Parity

open Classical in
/-- The indicator `[P] ∈ {0, 1}` of a proposition. -/
def ind (P : Prop) : ℕ := if P then 1 else 0

/-- The condition defining the terms of `gaugeSign` (LS §2.4), in the truth values
`a = p₁(β)`, `b = p₁(σ⁻¹β)`, `d = p₂(β)`, `e = p₂(σ⁻¹β)`. -/
def signCond (a b d e : Prop) : Prop := (a ∧ ¬b ∧ d ∧ e) ∨ (a ∧ b ∧ ¬d ∧ e)

/-- The condition defining the terms of `gaugeTwoCocycle`, in the truth values
`a = p(β)`, `b = p(σ⁻¹β)`, `c = p((στ)⁻¹β)`. -/
def cocycleCond (a b c : Prop) : Prop := a ∧ ¬b ∧ c

/-- The parity identity behind LS Lemma 2.4.A, checked on all `2⁶` truth values; the primed
values are those at `-β`, where a gauge takes the opposite values. -/
theorem parity_identity (a b c d e f a' b' c' d' e' f' : Prop) (ha : a' ↔ ¬a) (hb : b' ↔ ¬b)
    (hc : c' ↔ ¬c) (hd : d' ↔ ¬d) (he : e' ↔ ¬e) (hf : f' ↔ ¬f) :
    (ind (signCond a b d e) + ind (signCond b c e f) + ind (signCond a c d f) +
        (ind (signCond a' b' d' e') + ind (signCond b' c' e' f') +
          ind (signCond a' c' d' f'))) % 2 =
      (ind (cocycleCond a b c) + ind (cocycleCond d e f) +
        (ind (cocycleCond a' b' c') + ind (cocycleCond d' e' f'))) % 2 := by
  obtain rfl := propext ha
  obtain rfl := propext hb
  obtain rfl := propext hc
  obtain rfl := propext hd
  obtain rfl := propext he
  obtain rfl := propext hf
  by_cases a <;> by_cases b <;> by_cases c <;> by_cases d <;> by_cases e <;> by_cases f <;>
    simp [ind, signCond, cocycleCond, *]

end Parity

section SignProducts

variable {X : Type w} [AddCommGroup X] {Y : Type x} [AddCommGroup Y]
  (pair : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ)

/-- `∏_{β ∈ R} ((-1) ⊗ β)^{e(β)}` in `T̂`. -/
def sgnProd (R : Finset X) (e : X → ℕ) : Multiplicative Y →* ℂˣ :=
  ∏ β ∈ R, tensorPoint pair (-1) β ^ e β

theorem prod_filter_eq_sgnProd (R : Finset X) (C : X → Prop) {inst : DecidablePred C} :
    ∏ β ∈ R with C β, tensorPoint pair (-1) β = sgnProd pair R (fun β => ind (C β)) := by
  rw [sgnProd, Finset.prod_filter]
  refine Finset.prod_congr rfl fun β _ => ?_
  by_cases h : C β
  · simp only [ind, h, ↓reduceIte, T_pow_one]
  · simp only [ind, h, ↓reduceIte, T_pow_zero]

theorem sgnProd_congr (R : Finset X) {e e' : X → ℕ} (h : ∀ β ∈ R, e β = e' β) :
    sgnProd pair R e = sgnProd pair R e' :=
  Finset.prod_congr rfl fun β hβ => by rw [h β hβ]

theorem sgnProd_mul (R : Finset X) (e e' : X → ℕ) :
    sgnProd pair R e * sgnProd pair R e' = sgnProd pair R (fun β => e β + e' β) := by
  simp only [sgnProd, ← Finset.prod_mul_distrib, T_pow_add]

theorem sgnProd_inv (R : Finset X) (e : X → ℕ) : (sgnProd pair R e)⁻¹ = sgnProd pair R e := by
  rw [sgnProd, T_prod_inv]
  exact Finset.prod_congr rfl fun β _ => by rw [T_inv_pow, sign_inv]

/-- A product of signs over a set `R` with a gauge `p` depends only on the parities of
`e(β) + e(-β)`. -/
theorem sgnProd_eq_of_parity (R : Finset X) (p : X → Prop) (hR : ∀ β ∈ R, -β ∈ R)
    (hp : ∀ β ∈ R, p (-β) ↔ ¬ p β) {e e' : X → ℕ}
    (h : ∀ β ∈ R, (e β + e (-β)) % 2 = (e' β + e' (-β)) % 2) :
    sgnProd pair R e = sgnProd pair R e' := by
  classical
  have key : ∀ e : X → ℕ, sgnProd pair R e =
      ∏ β ∈ R with p β, tensorPoint pair (-1) β ^ ((e β + e (-β)) % 2) := by
    intro e
    rw [sgnProd, ← Finset.prod_filter_mul_prod_filter_not R p]
    have hneg : ∏ β ∈ R with ¬ p β, tensorPoint pair (-1) β ^ e β =
        ∏ β ∈ R with p β, tensorPoint pair (-1) β ^ e (-β) := by
      refine Finset.prod_nbij' (fun β => -β) (fun β => -β) ?_ ?_ ?_ ?_ ?_
      · intro β hβ
        rw [Finset.mem_filter] at hβ ⊢
        exact ⟨hR β hβ.1, (hp β hβ.1).2 hβ.2⟩
      · intro β hβ
        rw [Finset.mem_filter] at hβ ⊢
        exact ⟨hR β hβ.1, fun h' => (hp β hβ.1).1 h' hβ.2⟩
      · intro β _
        exact neg_neg β
      · intro β _
        exact neg_neg β
      · intro β _
        simp only [neg_neg, sign_neg]
    rw [hneg, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun β _ => ?_
    rw [T_pow_add, sign_pow_mod]
  rw [key e, key e']
  exact Finset.prod_congr rfl fun β hβ => by rw [h β (Finset.mem_filter.1 hβ).1]

end SignProducts

section PartI

variable {W : Type u} [Group W] {Γ : Type v} [Group Γ] (q : W →* Γ)
  {X : Type w} [AddCommGroup X] (ρX : Representation ℤ Γ X)
  {Y : Type x} [AddCommGroup Y] (ρY : Representation ℤ Γ Y) (pair : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ)

theorem dualAct_sgnProd (hpair : ∀ σ x y, pair (ρX σ x) (ρY σ y) = pair x y) (R : Finset X)
    (hR : ∀ w, ∀ β ∈ R, ρX (q w) β ∈ R) (v : W) (e : X → ℕ) :
    dualAct q ρY v (sgnProd pair R e) = sgnProd pair R (fun β => e (ρX (q v)⁻¹ β)) := by
  rw [sgnProd, dualAct_prod]
  refine Finset.prod_nbij' (fun β => ρX (q v) β) (fun β => ρX (q v)⁻¹ β) ?_ ?_ ?_ ?_ ?_
  · exact fun β hβ => hR v β hβ
  · intro β hβ
    rw [← map_inv]
    exact hR v⁻¹ β hβ
  · intro β _
    exact ρX.inv_self_apply _ _
  · intro β _
    exact ρX.self_inv_apply _ _
  · intro β _
    rw [dualAct_pow, dualAct_tensorPoint q ρX ρY pair hpair]
    simp only [ρX.inv_self_apply]

theorem gaugeSign_eq_sgnProd (R : Finset X) (p₁ p₂ : X → Prop) (σ : Γ) :
    gaugeSign ρX pair R p₁ p₂ σ = sgnProd pair R (fun β =>
      ind (signCond (p₁ β) (p₁ (ρX σ⁻¹ β)) (p₂ β) (p₂ (ρX σ⁻¹ β)))) := by
  unfold gaugeSign
  exact prod_filter_eq_sgnProd pair R _

theorem gaugeTwoCocycle_eq_sgnProd (R : Finset X) (p : X → Prop) (σ τ : Γ) :
    gaugeTwoCocycle ρX pair R p σ τ = sgnProd pair R (fun β =>
      ind (cocycleCond (p β) (p (ρX σ⁻¹ β)) (p (ρX (σ * τ)⁻¹ β)))) := by
  unfold gaugeTwoCocycle
  exact prod_filter_eq_sgnProd pair R _

/-- LS Lemma 2.4.A: for gauges `p, p₀` on `R`, the coboundary of `σ ↦ s_{p/p₀}(σ)` is
`t_p · t_{p₀}⁻¹`. -/
theorem cobdry_gaugeSign (hpair : ∀ σ x y, pair (ρX σ x) (ρY σ y) = pair x y) (R : Finset X)
    (hR : ∀ w, ∀ β ∈ R, ρX (q w) β ∈ R) (hneg : ∀ β ∈ R, -β ∈ R) (p p₀ : X → Prop)
    (hp : ∀ β ∈ R, p (-β) ↔ ¬ p β) (hp₀ : ∀ β ∈ R, p₀ (-β) ↔ ¬ p₀ β) (v w : W) :
    cobdry q ρY (fun w => gaugeSign ρX pair R p p₀ (q w)) v w =
      gaugeTwoCocycle ρX pair R p (q v) (q w) *
        (gaugeTwoCocycle ρX pair R p₀ (q v) (q w))⁻¹ := by
  simp only [cobdry]
  rw [show q (v * w) = q v * q w from map_mul q v w]
  simp only [gaugeSign_eq_sgnProd, gaugeTwoCocycle_eq_sgnProd,
    dualAct_sgnProd q ρX ρY pair hpair R hR, sgnProd_inv, sgnProd_mul]
  apply sgnProd_eq_of_parity pair R p hneg hp
  intro β hβ
  have h1 : ρX (q v)⁻¹ β ∈ R := by
    rw [← map_inv]
    exact hR v⁻¹ β hβ
  have h2 : ρX (q v * q w)⁻¹ β ∈ R := by
    rw [← map_mul, ← map_inv]
    exact hR (v * w)⁻¹ β hβ
  have hc : ∀ γ, ρX (q w)⁻¹ (ρX (q v)⁻¹ γ) = ρX (q v * q w)⁻¹ γ := by
    intro γ
    rw [mul_inv_rev, map_mul, Module.End.mul_apply]
  simp only [hc, map_neg]
  exact parity_identity _ _ _ _ _ _ _ _ _ _ _ _ (hp β hβ) (hp _ h1) (hp _ h2) (hp₀ β hβ)
    (hp₀ _ h1) (hp₀ _ h2)

end PartI

section Coset

variable {W : Type u} [Group W]

theorem cosetRep_spec {H : Subgroup W} {A S : Set W} (hS : IsRightTransversalIn H A S) {a : W}
    (ha : a ∈ A) : cosetRep H S a ∈ S ∧ a * (cosetRep H S a)⁻¹ ∈ H := by
  have h : ∃ t, t ∈ S ∧ a * t⁻¹ ∈ H := (hS.2 a ha).exists
  rw [cosetRep, dite_eq_left h]
  exact h.choose_spec

theorem cosetRep_eq {H : Subgroup W} {A S : Set W} (hS : IsRightTransversalIn H A S) {a t : W}
    (ha : a ∈ A) (ht : t ∈ S) (hat : a * t⁻¹ ∈ H) : cosetRep H S a = t :=
  (hS.2 a ha).unique (cosetRep_spec hS ha) ⟨ht, hat⟩

theorem cosetRep_mem {H : Subgroup W} {S : Set W} (hS : IsRightTransversalIn H Set.univ S)
    (a : W) : cosetRep H S a ∈ S :=
  (cosetRep_spec hS (Set.mem_univ a)).1

theorem cosetCocycle_mem {H : Subgroup W} {S : Set W} (hS : IsRightTransversalIn H Set.univ S)
    (t w : W) : cosetCocycle H S t w ∈ H :=
  (cosetRep_spec hS (Set.mem_univ _)).2

theorem cosetRep_mul_left {H : Subgroup W} {S : Set W} (hS : IsRightTransversalIn H Set.univ S)
    {h : W} (hh : h ∈ H) (a : W) : cosetRep H S (h * a) = cosetRep H S a := by
  obtain ⟨h1, h2⟩ := cosetRep_spec hS (Set.mem_univ a)
  refine cosetRep_eq hS (Set.mem_univ _) h1 ?_
  rw [mul_assoc]
  exact H.mul_mem hh h2

theorem cosetCocycle_mul {H : Subgroup W} {S : Set W} (hS : IsRightTransversalIn H Set.univ S)
    (t v w : W) :
    cosetCocycle H S t (v * w) =
      cosetCocycle H S t v * cosetCocycle H S (cosetRep H S (t * v)) w := by
  have e : t * (v * w) = cosetCocycle H S t v * (cosetRep H S (t * v) * w) := by
    unfold cosetCocycle
    group
  have hr : cosetRep H S (t * (v * w)) = cosetRep H S (cosetRep H S (t * v) * w) := by
    rw [e, cosetRep_mul_left hS (cosetCocycle_mem hS t v)]
  unfold cosetCocycle
  rw [hr]
  group

theorem cosetRep_mul_inv {H : Subgroup W} {S : Set W} (hS : IsRightTransversalIn H Set.univ S)
    {t : W} (ht : t ∈ S) (v : W) : cosetRep H S (cosetRep H S (t * v) * v⁻¹) = t := by
  have e : cosetRep H S (t * v) * v⁻¹ = (cosetCocycle H S t v)⁻¹ * t := by
    unfold cosetCocycle
    group
  rw [e, cosetRep_mul_left hS (H.inv_mem (cosetCocycle_mem hS t v))]
  exact cosetRep_eq hS (Set.mem_univ _) ht (by simp)

theorem eq_of_mem_transversal {H : Subgroup W} {S : Set W}
    (hS : IsRightTransversalIn H Set.univ S) {t t₁ : W} (ht : t ∈ S) (ht₁ : t₁ ∈ S)
    (h : t₁ * t⁻¹ ∈ H) : t = t₁ :=
  (hS.2 t₁ (Set.mem_univ _)).unique ⟨ht, h⟩ ⟨ht₁, by simp⟩

end Coset

section Stab

variable {W : Type u} [Group W] {Γ : Type v} [Group Γ] (q : W →* Γ)
  {X : Type w} [AddCommGroup X] (ρ : Representation ℤ Γ X)

theorem mem_plusStabilizer {α : X} {w : W} :
    w ∈ plusStabilizer q ρ α ↔ ρ (q w) α = α := Iff.rfl

theorem mem_pmStabilizer {α : X} {w : W} :
    w ∈ pmStabilizer q ρ α ↔ ρ (q w) α = α ∨ ρ (q w) α = -α := Iff.rfl

theorem plusStabilizer_le (α : X) : plusStabilizer q ρ α ≤ pmStabilizer q ρ α :=
  fun _ h => Or.inl h

theorem apply_inv_of_fix {α : X} {g : Γ} (h : ρ g α = α) : ρ g⁻¹ α = α :=
  calc ρ g⁻¹ α = ρ g⁻¹ (ρ g α) := by rw [h]
    _ = α := ρ.inv_self_apply _ _

theorem apply_inv_of_flip {α : X} {g : Γ} (h : ρ g α = -α) : ρ g⁻¹ α = -α := by
  have h' := ρ.inv_self_apply g α
  rw [h, map_neg] at h'
  exact neg_eq_iff_eq_neg.mp h'

theorem flip_of_not_plus {α : X} {u : W} (hu : u ∈ pmStabilizer q ρ α)
    (hu' : u ∉ plusStabilizer q ρ α) : ρ (q u) α = -α :=
  (mem_pmStabilizer q ρ).1 hu |>.resolve_left hu'

theorem inv_apply_of_mem_plus {α : X} {u : W} (hu : u ∈ plusStabilizer q ρ α) :
    ρ (q u)⁻¹ α = α :=
  apply_inv_of_fix ρ hu

theorem inv_apply_of_not_plus {α : X} {u : W} (hu : u ∈ pmStabilizer q ρ α)
    (hu' : u ∉ plusStabilizer q ρ α) : ρ (q u)⁻¹ α = -α :=
  apply_inv_of_flip ρ (flip_of_not_plus q ρ hu hu')

theorem conj_mem_plus_of_flip {α : X} {g x : W} (hg : ρ (q g) α = -α)
    (hx : x ∈ plusStabilizer q ρ α) : g * x * g⁻¹ ∈ plusStabilizer q ρ α := by
  rw [mem_plusStabilizer] at hx ⊢
  simp only [map_mul, map_inv, Module.End.mul_apply]
  rw [apply_inv_of_flip ρ hg, map_neg, hx, map_neg, hg, neg_neg]

theorem mul_mem_plus_of_flip {α : X} {g g' : W} (hg : ρ (q g) α = -α) (hg' : ρ (q g') α = -α) :
    g * g' ∈ plusStabilizer q ρ α := by
  rw [mem_plusStabilizer, map_mul, map_mul, Module.End.mul_apply, hg', map_neg, hg, neg_neg]

theorem mul_inv_mem_plus_of_flip {α : X} {g g' : W} (hg : ρ (q g) α = -α)
    (hg' : ρ (q g') α = -α) : g * g'⁻¹ ∈ plusStabilizer q ρ α := by
  rw [mem_plusStabilizer, map_mul, map_inv, map_mul, Module.End.mul_apply,
    apply_inv_of_flip ρ hg', map_neg, hg, neg_neg]

end Stab

section Chi

variable {W : Type u} [Group W] {Γ : Type v} [Group Γ] {q : W →* Γ}
  {X : Type w} [AddCommGroup X] {ρ : Representation ℤ Γ X} {R : Finset X} {χ : X → W → ℂˣ}

theorem chi_one (hχ : IsWeilChiDatum q ρ R χ) {α : X} (hα : α ∈ R) : χ α 1 = 1 := by
  have h := hχ.map_mul α hα 1 (one_mem _) 1 (one_mem _)
  rw [one_mul] at h
  simpa using h

theorem chi_inv (hχ : IsWeilChiDatum q ρ R χ) {α : X} (hα : α ∈ R) {x : W}
    (hx : x ∈ plusStabilizer q ρ α) : χ α x⁻¹ = (χ α x)⁻¹ := by
  have h := hχ.map_mul α hα x hx x⁻¹ (inv_mem hx)
  rw [mul_inv_cancel, chi_one hχ hα] at h
  exact eq_inv_of_mul_eq_one_right h.symm

theorem chi_conj_fix (hχ : IsWeilChiDatum q ρ R χ) {α : X} (hα : α ∈ R) {g x : W}
    (hg : ρ (q g) α = α) (hx : x ∈ plusStabilizer q ρ α) : χ α (g * x * g⁻¹) = χ α x := by
  have h := hχ.galois α hα g x hx
  rwa [hg] at h

theorem chi_conj_flip (hχ : IsWeilChiDatum q ρ R χ) {α : X} (hα : α ∈ R) {g x : W}
    (hg : ρ (q g) α = -α) (hx : x ∈ plusStabilizer q ρ α) :
    χ α (g * x * g⁻¹) = (χ α x)⁻¹ := by
  have h := hχ.galois α hα g x hx
  rw [hg, hχ.neg α hα _ (conj_mem_plus_of_flip q ρ hg hx)] at h
  rw [← h, inv_inv]

end Chi

section Section

variable {W : Type u} [Group W] {Γ : Type v} [Group Γ] {q : W →* Γ}
  {X : Type w} [AddCommGroup X] {ρ : Representation ℤ Γ X} {R : Finset X} {χ : X → W → ℂˣ}
  {α : X} {v₀ v₁ : W}

theorem cosetRep_plus (htr : IsRightTransversalIn (plusStabilizer q ρ α) (pmStabilizer q ρ α)
      {v₀, v₁}) (hv₀ : v₀ ∈ plusStabilizer q ρ α) {u : W} (hu : u ∈ plusStabilizer q ρ α) :
    cosetRep (plusStabilizer q ρ α) {v₀, v₁} (v₀ * u) = v₀ :=
  cosetRep_eq htr (plusStabilizer_le q ρ α (mul_mem hv₀ hu)) (Set.mem_insert _ _)
    (mul_mem (mul_mem hv₀ hu) (inv_mem hv₀))

theorem cosetRep_minus (htr : IsRightTransversalIn (plusStabilizer q ρ α) (pmStabilizer q ρ α)
      {v₀, v₁}) (hv₀ : v₀ ∈ plusStabilizer q ρ α) {u : W} (hu : u ∈ pmStabilizer q ρ α)
    (hu' : u ∉ plusStabilizer q ρ α) :
    cosetRep (plusStabilizer q ρ α) {v₀, v₁} (v₀ * u) = v₁ := by
  have hA : v₀ * u ∈ (pmStabilizer q ρ α : Set W) := mul_mem (plusStabilizer_le q ρ α hv₀) hu
  obtain ⟨h1, h2⟩ := cosetRep_spec htr hA
  rcases h1 with h1 | h1
  · exfalso
    rw [h1] at h2
    apply hu'
    have h3 := mul_mem (mul_mem (inv_mem hv₀) h2) hv₀
    have e : v₀⁻¹ * (v₀ * u * v₀⁻¹) * v₀ = u := by group
    rwa [e] at h3
  · exact h1

theorem minus_facts (htr : IsRightTransversalIn (plusStabilizer q ρ α) (pmStabilizer q ρ α)
      {v₀, v₁}) (hv₀ : v₀ ∈ plusStabilizer q ρ α) {u : W} (hu : u ∈ pmStabilizer q ρ α)
    (hu' : u ∉ plusStabilizer q ρ α) :
    v₀ * u * v₁⁻¹ ∈ plusStabilizer q ρ α ∧ ρ (q v₁) α = -α := by
  have h2 := (cosetRep_spec htr (mul_mem (plusStabilizer_le q ρ α hv₀) hu)).2
  rw [cosetRep_minus htr hv₀ hu hu'] at h2
  refine ⟨h2, ?_⟩
  have hv₁ : v₁ ∈ pmStabilizer q ρ α := htr.1 (by simp)
  refine ((mem_pmStabilizer q ρ).1 hv₁).resolve_left fun h => hu' ?_
  have h3 := mul_mem (mul_mem (inv_mem hv₀) h2) (show v₁ ∈ plusStabilizer q ρ α from h)
  have e : v₀⁻¹ * (v₀ * u * v₁⁻¹) * v₁ = u := by group
  rwa [e] at h3

theorem chiSection_plus (htr : IsRightTransversalIn (plusStabilizer q ρ α) (pmStabilizer q ρ α)
      {v₀, v₁}) (hv₀ : v₀ ∈ plusStabilizer q ρ α) {u : W} (hu : u ∈ plusStabilizer q ρ α) :
    chiSection q ρ χ α v₀ v₁ u = χ α (v₀ * u * v₀⁻¹) := by
  rw [chiSection, cosetCocycle, cosetRep_plus htr hv₀ hu]

theorem chiSection_minus (htr : IsRightTransversalIn (plusStabilizer q ρ α) (pmStabilizer q ρ α)
      {v₀, v₁}) (hv₀ : v₀ ∈ plusStabilizer q ρ α) {u : W} (hu : u ∈ pmStabilizer q ρ α)
    (hu' : u ∉ plusStabilizer q ρ α) :
    chiSection q ρ χ α v₀ v₁ u = χ α (v₀ * u * v₁⁻¹) := by
  rw [chiSection, cosetCocycle, cosetRep_minus htr hv₀ hu hu']

open Classical in
/-- The section `s(u) = χ_α(v₀(u))` of LS (2.5) is multiplicative up to the sign
`(-1)` when both factors reverse `α`, and up to inversion of the second factor when the first
reverses `α`. -/
theorem chiSection_mul (hχ : IsWeilChiDatum q ρ R χ) (hα : α ∈ R)
    (htr : IsRightTransversalIn (plusStabilizer q ρ α) (pmStabilizer q ρ α) {v₀, v₁})
    (hv₀ : v₀ ∈ plusStabilizer q ρ α) {u u' : W} (hu : u ∈ pmStabilizer q ρ α)
    (hu' : u' ∈ pmStabilizer q ρ α) :
    chiSection q ρ χ α v₀ v₁ (u * u') = chiSection q ρ χ α v₀ v₁ u *
      (if u ∈ plusStabilizer q ρ α then chiSection q ρ χ α v₀ v₁ u'
        else (chiSection q ρ χ α v₀ v₁ u')⁻¹) *
      (if u ∉ plusStabilizer q ρ α ∧ u' ∉ plusStabilizer q ρ α then -1 else 1) := by
  have conj0 : ∀ {x : W}, x ∈ plusStabilizer q ρ α → v₀ * x * v₀⁻¹ ∈ plusStabilizer q ρ α :=
    fun hx => mul_mem (mul_mem hv₀ hx) (inv_mem hv₀)
  by_cases h : u ∈ plusStabilizer q ρ α <;> by_cases h' : u' ∈ plusStabilizer q ρ α
  · rw [ite_eq_left h, ite_eq_right (fun hc => hc.1 h), mul_one, chiSection_plus htr hv₀ (mul_mem h h'),
      chiSection_plus htr hv₀ h, chiSection_plus htr hv₀ h',
      ← hχ.map_mul α hα _ (conj0 h) _ (conj0 h')]
    congr 1
    group
  · have huu' : u * u' ∉ plusStabilizer q ρ α := fun hm =>
      h' (by simpa using mul_mem (inv_mem h) hm)
    obtain ⟨m', -⟩ := minus_facts htr hv₀ hu' h'
    rw [ite_eq_left h, ite_eq_right (fun hc => hc.1 h), mul_one,
      chiSection_minus htr hv₀ (mul_mem hu hu') huu', chiSection_plus htr hv₀ h,
      chiSection_minus htr hv₀ hu' h', ← hχ.map_mul α hα _ (conj0 h) _ m']
    congr 1
    group
  · have huu' : u * u' ∉ plusStabilizer q ρ α := fun hm =>
      h (by simpa using mul_mem hm (inv_mem h'))
    obtain ⟨m, hv₁⟩ := minus_facts htr hv₀ hu h
    rw [ite_eq_right h, ite_eq_right (fun hc => hc.2 h'), mul_one,
      chiSection_minus htr hv₀ (mul_mem hu hu') huu', chiSection_minus htr hv₀ hu h,
      chiSection_plus htr hv₀ h', chi_conj_fix hχ hα hv₀ h',
      show v₀ * (u * u') * v₁⁻¹ = (v₀ * u * v₁⁻¹) * (v₁ * u' * v₁⁻¹) by group,
      hχ.map_mul α hα _ m _ (conj_mem_plus_of_flip q ρ hv₁ h'), chi_conj_flip hχ hα hv₁ h']
  · obtain ⟨m, hv₁⟩ := minus_facts htr hv₀ hu h
    obtain ⟨m', -⟩ := minus_facts htr hv₀ hu' h'
    have hfu := flip_of_not_plus q ρ hu h
    have hfu' := flip_of_not_plus q ρ hu' h'
    have huu' : u * u' ∈ plusStabilizer q ρ α := mul_mem_plus_of_flip q ρ hfu hfu'
    have hy : u' * v₁⁻¹ ∈ plusStabilizer q ρ α := mul_inv_mem_plus_of_flip q ρ hfu' hv₁
    have hx₂ := conj_mem_plus_of_flip q ρ hv₁ hy
    have hv₁₁ : v₁ * v₁ ∈ plusStabilizer q ρ α := mul_mem_plus_of_flip q ρ hv₁ hv₁
    have hx₃ : v₁ * v₁ * v₀⁻¹ ∈ plusStabilizer q ρ α := mul_mem hv₁₁ (inv_mem hv₀)
    have hχy : χ α (u' * v₁⁻¹) = (χ α v₀)⁻¹ * chiSection q ρ χ α v₀ v₁ u' := by
      rw [chiSection_minus htr hv₀ hu' h', ← chi_inv hχ hα hv₀,
        ← hχ.map_mul α hα _ (inv_mem hv₀) _ m']
      congr 1
      group
    have hχ₃ : χ α (v₁ * v₁ * v₀⁻¹) = -1 * (χ α v₀)⁻¹ := by
      rw [hχ.map_mul α hα _ hv₁₁ _ (inv_mem hv₀), hχ.symmetric α hα v₁ hv₁, chi_inv hχ hα hv₀]
    rw [ite_eq_right h, ite_eq_left ⟨h, h'⟩, chiSection_plus htr hv₀ huu', chiSection_minus htr hv₀ hu h,
      show v₀ * (u * u') * v₀⁻¹ =
        (v₀ * u * v₁⁻¹) * (v₁ * (u' * v₁⁻¹) * v₁⁻¹) * (v₁ * v₁ * v₀⁻¹) by group,
      hχ.map_mul α hα _ (mul_mem m hx₂) _ hx₃, hχ.map_mul α hα _ m _ hx₂,
      chi_conj_flip hχ hα hv₁ hy, hχy, hχ₃]
    generalize χ α (v₀ * u * v₁⁻¹) = A
    generalize chiSection q ρ χ α v₀ v₁ u' = B
    generalize χ α v₀ = C
    rw [mul_inv_rev, inv_inv]
    calc A * (B⁻¹ * C) * (-1 * C⁻¹) = A * B⁻¹ * -1 * (C * C⁻¹) := by ac_rfl
      _ = A * B⁻¹ * -1 := by rw [mul_inv_cancel, mul_one]

end Section

section Orbit

variable {W : Type u} [Group W] {Γ : Type v} [Group Γ] (q : W →* Γ)
  {X : Type w} [AddCommGroup X] (ρX : Representation ℤ Γ X)
  {Y : Type x} [AddCommGroup Y] (ρY : Representation ℤ Γ Y) (pair : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ)

/-- With `t v = u t'` (`t' = cosetRep (t v)`, `u = cosetCocycle t v`): `σ_v σ_{t'}⁻¹ = σ_t⁻¹ σ_u`. -/
theorem act_rep (H : Subgroup W) (S : Set W) (α : X) (t v : W) :
    ρX (q v) (ρX (q (cosetRep H S (t * v)))⁻¹ α) =
      ρX (q t)⁻¹ (ρX (q (cosetCocycle H S t v)) α) := by
  have e : q v * (q (cosetRep H S (t * v)))⁻¹ = (q t)⁻¹ * q (cosetCocycle H S t v) := by
    simp only [cosetCocycle, map_mul, map_inv]
    group
  calc ρX (q v) (ρX (q (cosetRep H S (t * v)))⁻¹ α)
        = ρX (q v * (q (cosetRep H S (t * v)))⁻¹) α := by rw [map_mul, Module.End.mul_apply]
    _ = ρX ((q t)⁻¹ * q (cosetCocycle H S t v)) α := by rw [e]
    _ = ρX (q t)⁻¹ (ρX (q (cosetCocycle H S t v)) α) := by rw [map_mul, Module.End.mul_apply]

/-- With `t g = u t'`: `σ_g⁻¹ σ_t⁻¹ = σ_{t'}⁻¹ σ_u⁻¹`. -/
theorem act_inv_rep (H : Subgroup W) (S : Set W) (α : X) (t g : W) :
    ρX (q g)⁻¹ (ρX (q t)⁻¹ α) =
      ρX (q (cosetRep H S (t * g)))⁻¹ (ρX (q (cosetCocycle H S t g))⁻¹ α) := by
  have e : (q g)⁻¹ * (q t)⁻¹ =
      (q (cosetRep H S (t * g)))⁻¹ * (q (cosetCocycle H S t g))⁻¹ := by
    simp only [cosetCocycle, map_mul, map_inv]
    group
  calc ρX (q g)⁻¹ (ρX (q t)⁻¹ α) = ρX ((q g)⁻¹ * (q t)⁻¹) α := by
        rw [map_mul, Module.End.mul_apply]
    _ = _ := by rw [e, map_mul, Module.End.mul_apply]

open Classical in
theorem tensorPoint_act_rep {α : X} {S : Set W}
    (hS : IsRightTransversalIn (pmStabilizer q ρX α) Set.univ S) (z : ℂˣ) (t v : W) :
    tensorPoint pair z (ρX (q v) (ρX (q (cosetRep (pmStabilizer q ρX α) S (t * v)))⁻¹ α)) =
      tensorPoint pair
        (if cosetCocycle (pmStabilizer q ρX α) S t v ∈ plusStabilizer q ρX α then z else z⁻¹)
        (ρX (q t)⁻¹ α) := by
  rw [act_rep]
  by_cases hu : cosetCocycle (pmStabilizer q ρX α) S t v ∈ plusStabilizer q ρX α
  · rw [ite_eq_left hu, show ρX (q (cosetCocycle (pmStabilizer q ρX α) S t v)) α = α from hu]
  · rw [ite_eq_right hu, flip_of_not_plus q ρX (cosetCocycle_mem hS t v) hu, map_neg,
      tensorPoint_neg]

variable {χ : X → W → ℂˣ}

open Classical in
theorem orbit_dual (hpair : ∀ σ x y, pair (ρX σ x) (ρY σ y) = pair x y) {α : X} {S : Finset W}
    (hS : IsRightTransversalIn (pmStabilizer q ρX α) Set.univ (S : Set W)) (v₀ v₁ v w : W) :
    dualAct q ρY v (orbitCochain q ρX pair χ α S v₀ v₁ w) =
      ∏ t ∈ S, tensorPoint pair
        (if cosetCocycle (pmStabilizer q ρX α) S t v ∈ plusStabilizer q ρX α then
          chiSection q ρX χ α v₀ v₁ (cosetCocycle (pmStabilizer q ρX α) S
            (cosetRep (pmStabilizer q ρX α) S (t * v)) w)
        else (chiSection q ρX χ α v₀ v₁ (cosetCocycle (pmStabilizer q ρX α) S
            (cosetRep (pmStabilizer q ρX α) S (t * v)) w))⁻¹)
        (ρX (q t)⁻¹ α) := by
  rw [orbitCochain, dualAct_prod]
  symm
  refine Finset.prod_nbij' (fun t => cosetRep (pmStabilizer q ρX α) S (t * v))
    (fun t => cosetRep (pmStabilizer q ρX α) S (t * v⁻¹)) ?_ ?_ ?_ ?_ ?_
  · intro t _
    exact cosetRep_mem hS _
  · intro t _
    exact cosetRep_mem hS _
  · intro t ht
    exact cosetRep_mul_inv hS ht v
  · intro t ht
    simpa using cosetRep_mul_inv hS ht v⁻¹
  · intro t _
    rw [dualAct_tensorPoint q ρX ρY pair hpair, tensorPoint_act_rep q ρX pair hS]

theorem orbit_mul {α : X} {S : Finset W}
    (hS : IsRightTransversalIn (pmStabilizer q ρX α) Set.univ (S : Set W)) (v₀ v₁ v w : W) :
    orbitCochain q ρX pair χ α S v₀ v₁ (v * w) =
      ∏ t ∈ S, tensorPoint pair
        (chiSection q ρX χ α v₀ v₁ (cosetCocycle (pmStabilizer q ρX α) S t v *
          cosetCocycle (pmStabilizer q ρX α) S (cosetRep (pmStabilizer q ρX α) S (t * v)) w))
        (ρX (q t)⁻¹ α) := by
  rw [orbitCochain]
  exact Finset.prod_congr rfl fun t _ => by rw [cosetCocycle_mul hS]

/-- The coboundary of the orbit cochain of LS (2.5): a sign `(-1) ⊗ σ_t⁻¹α` for each
representative `t` with `u_t(v) ∉ W_{+α}` and `u_{t'}(w) ∉ W_{+α}`. -/
theorem cobdry_orbitCochain (hpair : ∀ σ x y, pair (ρX σ x) (ρY σ y) = pair x y)
    {R : Finset X} (hχ : IsWeilChiDatum q ρX R χ) {α : X} (hα : α ∈ R) {S : Finset W}
    (hS : IsRightTransversalIn (pmStabilizer q ρX α) Set.univ (S : Set W)) {v₀ v₁ : W}
    (htr : IsRightTransversalIn (plusStabilizer q ρX α) (pmStabilizer q ρX α) {v₀, v₁})
    (hv₀ : v₀ ∈ plusStabilizer q ρX α) (v w : W) :
    cobdry q ρY (orbitCochain q ρX pair χ α S v₀ v₁) v w =
      ∏ t ∈ S, tensorPoint pair (-1) (ρX (q t)⁻¹ α) ^
        ind (cosetCocycle (pmStabilizer q ρX α) S t v ∉ plusStabilizer q ρX α ∧
          cosetCocycle (pmStabilizer q ρX α) S (cosetRep (pmStabilizer q ρX α) S (t * v)) w ∉
            plusStabilizer q ρX α) := by
  classical
  rw [cobdry, orbit_dual q ρX ρY pair hpair hS, orbit_mul q ρX pair hS, orbitCochain, T_prod_inv,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [← tensorPoint_mul_left, ← tensorPoint_inv_left, ← tensorPoint_mul_left,
    chiSection_mul hχ hα htr hv₀ (cosetCocycle_mem hS t v) (cosetCocycle_mem hS _ w), mul_inv,
    mul_inv_cancel_left]
  by_cases hc : cosetCocycle (pmStabilizer q ρX α) S t v ∉ plusStabilizer q ρX α ∧
      cosetCocycle (pmStabilizer q ρX α) S (cosetRep (pmStabilizer q ρX α) S (t * v)) w ∉
        plusStabilizer q ρX α
  · rw [ite_eq_left hc, inv_neg_one, ind, ite_eq_left hc, T_pow_one]
  · rw [ite_eq_right hc, inv_one, tensorPoint_one_left, ind, ite_eq_right hc, T_pow_zero]

end Orbit

section Choices

variable {W : Type u} [Group W] {Γ : Type v} [Group Γ] {q : W →* Γ}
  {X : Type w} [AddCommGroup X] {ρX : Representation ℤ Γ X} {R : Finset X}
  {Λ : Finset X} {S : X → Finset W} {v₀ v₁ : X → W}

theorem lam_mem (hR : ∀ w, ∀ β ∈ R, ρX (q w) β ∈ R) (hc : IsChiChoice q ρX R Λ S v₀ v₁)
    {α : X} (hα : α ∈ Λ) (t : W) : ρX (q t)⁻¹ α ∈ R := by
  rw [← map_inv]
  exact hR t⁻¹ α (hc.subset hα)

theorem orbit_eq (hc : IsChiChoice q ρX R Λ S v₀ v₁) {α α₁ : X} (hα : α ∈ Λ) (hα₁ : α₁ ∈ Λ)
    {g : W} (h : α₁ = ρX (q g) α ∨ α₁ = -ρX (q g) α) : α = α₁ :=
  (hc.orbit α₁ (hc.subset hα₁)).unique ⟨hα, g, h⟩ ⟨hα₁, 1, Or.inl (by simp)⟩

theorem lam_inj (hc : IsChiChoice q ρX R Λ S v₀ v₁) {α α₁ : X} {t t₁ : W} (hα : α ∈ Λ)
    (hα₁ : α₁ ∈ Λ) (ht : t ∈ S α) (ht₁ : t₁ ∈ S α₁)
    (h : ρX (q t)⁻¹ α = ρX (q t₁)⁻¹ α₁) : α = α₁ ∧ t = t₁ := by
  have e : α₁ = ρX (q (t₁ * t⁻¹)) α := by
    simp only [map_mul, map_inv, Module.End.mul_apply]
    rw [h, ρX.self_inv_apply]
  obtain rfl := orbit_eq hc hα hα₁ (Or.inl e)
  exact ⟨rfl, eq_of_mem_transversal (hc.transversal α hα) ht ht₁
    (plusStabilizer_le q ρX α e.symm)⟩

/-- `p₀(-σ_t⁻¹α) = -1` for the gauge `p₀` of the choices. -/
theorem not_choiceGauge_neg (hc : IsChiChoice q ρX R Λ S v₀ v₁) (hne : ∀ α ∈ R, -α ≠ α)
    {α : X} {t : W} (hα : α ∈ Λ) (ht : t ∈ S α) :
    ¬ choiceGauge q ρX Λ S (-(ρX (q t)⁻¹ α)) := by
  rintro ⟨α₁, hα₁, t₁, ht₁, h⟩
  have e : α₁ = -ρX (q (t₁ * t⁻¹)) α := by
    simp only [map_mul, map_inv, Module.End.mul_apply]
    rw [← map_neg, h, ρX.self_inv_apply]
  obtain rfl := orbit_eq hc hα hα₁ (Or.inr e)
  have hpm : t₁ * t⁻¹ ∈ pmStabilizer q ρX α := Or.inr (neg_eq_iff_eq_neg.mp e.symm)
  obtain rfl := eq_of_mem_transversal (hc.transversal α hα) ht ht₁ hpm
  apply hne α (hc.subset hα)
  have h' := congrArg (ρX (q t)) h
  rwa [map_neg, ρX.self_inv_apply] at h'

/-- Every element of `R` is `±σ_t⁻¹α` for some choice `α ∈ Λ` and representative `t`. -/
theorem exists_lam (hc : IsChiChoice q ρX R Λ S v₀ v₁) {β : X} (hβ : β ∈ R) :
    ∃ α ∈ Λ, ∃ t ∈ S α, β = ρX (q t)⁻¹ α ∨ β = -ρX (q t)⁻¹ α := by
  obtain ⟨α, ⟨hα, g, hg⟩, -⟩ := hc.orbit β hβ
  obtain ⟨ht, hh⟩ := cosetRep_spec (hc.transversal α hα) (Set.mem_univ g⁻¹)
  generalize cosetRep (pmStabilizer q ρX α) (↑(S α)) g⁻¹ = t at ht hh
  have key : ρX (q g) α = ρX (q t)⁻¹ α ∨ ρX (q g) α = -ρX (q t)⁻¹ α := by
    have e : q g = (q t)⁻¹ * q ((g⁻¹ * t⁻¹)⁻¹) := by
      simp only [map_mul, map_inv]
      group
    rw [e, map_mul, Module.End.mul_apply]
    rcases (mem_pmStabilizer q ρX).1 (inv_mem hh) with h | h
    · left
      rw [h]
    · right
      rw [h, map_neg]
  rcases hg with rfl | rfl <;> rcases key with k | k
  · exact ⟨α, hα, t, ht, Or.inl k⟩
  · exact ⟨α, hα, t, ht, Or.inr k⟩
  · exact ⟨α, hα, t, ht, Or.inr (by rw [k])⟩
  · exact ⟨α, hα, t, ht, Or.inl (by rw [k, neg_neg])⟩

/-- The gauge `p₀` of the choices is a gauge on `R`. -/
theorem choiceGauge_neg (hc : IsChiChoice q ρX R Λ S v₀ v₁) (hne : ∀ α ∈ R, -α ≠ α) :
    ∀ β ∈ R, choiceGauge q ρX Λ S (-β) ↔ ¬ choiceGauge q ρX Λ S β := by
  intro β hβ
  constructor
  · rintro h₁ ⟨α, hα, t, ht, rfl⟩
    exact not_choiceGauge_neg hc hne hα ht h₁
  · intro h
    obtain ⟨α, hα, t, ht, hβ' | hβ'⟩ := exists_lam hc hβ
    · exact absurd ⟨α, hα, t, ht, hβ'⟩ h
    · exact ⟨α, hα, t, ht, by rw [hβ', neg_neg]⟩

theorem cond_iff (hc : IsChiChoice q ρX R Λ S v₀ v₁) (hne : ∀ α ∈ R, -α ≠ α) {α : X}
    (hα : α ∈ Λ) {t t' t'' u u' : W} (ht : t ∈ S α) (ht' : t' ∈ S α) (ht'' : t'' ∈ S α)
    (hu : u ∈ pmStabilizer q ρX α) (hu' : u' ∈ pmStabilizer q ρX α) {σ τ : Γ}
    (h1 : ρX σ⁻¹ (ρX (q t)⁻¹ α) = ρX (q t')⁻¹ (ρX (q u)⁻¹ α))
    (h3 : ρX τ⁻¹ (ρX (q t')⁻¹ α) = ρX (q t'')⁻¹ (ρX (q u')⁻¹ α)) :
    (u ∉ plusStabilizer q ρX α ∧ u' ∉ plusStabilizer q ρX α) ↔
      cocycleCond (choiceGauge q ρX Λ S (ρX (q t)⁻¹ α))
        (choiceGauge q ρX Λ S (ρX σ⁻¹ (ρX (q t)⁻¹ α)))
        (choiceGauge q ρX Λ S (ρX (σ * τ)⁻¹ (ρX (q t)⁻¹ α))) := by
  have hp₀ : ∀ {t₀ : W}, t₀ ∈ S α → choiceGauge q ρX Λ S (ρX (q t₀)⁻¹ α) :=
    fun ht₀ => ⟨α, hα, _, ht₀, rfl⟩
  have h2 : ρX (σ * τ)⁻¹ (ρX (q t)⁻¹ α) = ρX τ⁻¹ (ρX σ⁻¹ (ρX (q t)⁻¹ α)) := by
    rw [mul_inv_rev, map_mul, Module.End.mul_apply]
  unfold cocycleCond
  rw [h2, h1]
  by_cases hup : u ∈ plusStabilizer q ρX α
  · rw [inv_apply_of_mem_plus q ρX hup]
    exact ⟨fun h => absurd hup h.1, fun h => absurd (hp₀ ht') h.2.1⟩
  · rw [inv_apply_of_not_plus q ρX hu hup, map_neg, map_neg, h3]
    by_cases hup' : u' ∈ plusStabilizer q ρX α
    · rw [inv_apply_of_mem_plus q ρX hup']
      exact ⟨fun h => absurd hup' h.2, fun h => absurd h.2.2 (not_choiceGauge_neg hc hne hα ht'')⟩
    · rw [inv_apply_of_not_plus q ρX hu' hup', map_neg, neg_neg]
      exact ⟨fun _ => ⟨hp₀ ht, not_choiceGauge_neg hc hne hα ht', hp₀ ht''⟩,
        fun _ => ⟨hup, hup'⟩⟩

theorem ind_congr {P Q : Prop} (h : P ↔ Q) : ind P = ind Q := by rw [propext h]

variable {Y : Type x} [AddCommGroup Y] (pair : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ)

/-- The signs of the orbit cochains assemble into `t_{p₀}`: the map `(α, t) ↦ σ_t⁻¹α` is a
bijection onto the set where `p₀ = 1`, and the sign conditions match. -/
theorem prod_orbit_signs (hR : ∀ w, ∀ β ∈ R, ρX (q w) β ∈ R)
    (hc : IsChiChoice q ρX R Λ S v₀ v₁) (hne : ∀ α ∈ R, -α ≠ α) (v w : W) :
    ∏ α ∈ Λ, ∏ t ∈ S α, tensorPoint pair (-1) (ρX (q t)⁻¹ α) ^
        ind (cosetCocycle (pmStabilizer q ρX α) (S α) t v ∉ plusStabilizer q ρX α ∧
          cosetCocycle (pmStabilizer q ρX α) (S α)
            (cosetRep (pmStabilizer q ρX α) (S α) (t * v)) w ∉ plusStabilizer q ρX α) =
      gaugeTwoCocycle ρX pair R (choiceGauge q ρX Λ S) (q v) (q w) := by
  classical
  rw [gaugeTwoCocycle_eq_sgnProd, sgnProd,
    ← Finset.prod_filter_mul_prod_filter_not R (choiceGauge q ρX Λ S)]
  have hrest : ∏ β ∈ R with ¬ choiceGauge q ρX Λ S β, tensorPoint pair (-1) β ^
      ind (cocycleCond (choiceGauge q ρX Λ S β) (choiceGauge q ρX Λ S (ρX (q v)⁻¹ β))
        (choiceGauge q ρX Λ S (ρX (q v * q w)⁻¹ β))) = 1 := by
    refine Finset.prod_eq_one fun β hβ => ?_
    rw [ind, ite_eq_right (fun h => (Finset.mem_filter.1 hβ).2 h.1), T_pow_zero]
  rw [hrest, T_mul_one, Finset.prod_sigma']
  refine Finset.prod_nbij (fun x => ρX (q x.2)⁻¹ x.1) ?_ ?_ ?_ ?_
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
    have hS := hc.transversal α hx.1
    refine congrArg (fun n => tensorPoint pair (-1) (ρX (q t)⁻¹ α) ^ n) (ind_congr ?_)
    exact cond_iff hc hne hx.1 hx.2 (cosetRep_mem hS _) (cosetRep_mem hS _)
      (cosetCocycle_mem hS t v) (cosetCocycle_mem hS _ w) (act_inv_rep q ρX _ _ α t v)
      (act_inv_rep q ρX _ _ α _ w)

end Choices

/-- **Langlands–Shelstad, Lemma 2.5.A.** The coboundary of the χ-data cochain `r_p` is the
2-cocycle `t_p` of the gauge `p`. -/
theorem chiCochainCoboundary : ChiCochainCoboundaryStatement.{u, v, w, x} := by
  intro W _ Γ _ q X _ Y _ ρX ρY pair hpair R hR hneg χ hχ Λ S v₀ v₁ hc p hp v w
  have hne : ∀ α ∈ R, -α ≠ α := fun α hα h => by
    have h' := hp α hα
    rw [h] at h'
    exact iff_not_self h'
  have hp₀ := choiceGauge_neg hc hne
  have horb : ∀ α ∈ Λ, cobdry q ρY (orbitCochain q ρX pair χ α (S α) (v₀ α) (v₁ α)) v w =
      ∏ t ∈ S α, tensorPoint pair (-1) (ρX (q t)⁻¹ α) ^
        ind (cosetCocycle (pmStabilizer q ρX α) (S α) t v ∉ plusStabilizer q ρX α ∧
          cosetCocycle (pmStabilizer q ρX α) (S α)
            (cosetRep (pmStabilizer q ρX α) (S α) (t * v)) w ∉ plusStabilizer q ρX α) :=
    fun α hα => cobdry_orbitCochain q ρX ρY pair hpair hχ (hc.subset hα) (hc.transversal α hα)
      (hc.pm_transversal α hα) (hc.v₀_mem α hα) v w
  show cobdry q ρY (fun w => gaugeSign ρX pair R p (choiceGauge q ρX Λ S) (q w) *
    ∏ α ∈ Λ, orbitCochain q ρX pair χ α (S α) (v₀ α) (v₁ α) w) v w = _
  rw [cobdry_mul, cobdry_prod, cobdry_gaugeSign q ρX ρY pair hpair R hR hneg p _ hp hp₀,
    Finset.prod_congr rfl horb, prod_orbit_signs pair hR hc hne, T_inv_mul_cancel_right]

section PairingRoots

/-! The hypotheses of `ChiCochainCoboundaryStatement` on `R`, the pairing and the gauge, for the
roots `R = pairingRootFinset P` of a root pairing with Galois-compatible actions
(`IsGaloisRootPairing`) and the gauge `basePositive P b` of a base (LS §2.6). -/

variable {ι : Type*} [Fintype ι] {X : Type w} [AddCommGroup X] {Y : Type x} [AddCommGroup Y]
  (P : RootPairing ι ℤ X Y)

theorem mem_pairingRootFinset {β : X} : β ∈ pairingRootFinset P ↔ ∃ i, P.root i = β := by
  simp [pairingRootFinset]

/-- The roots of a root pairing are stable under negation. -/
theorem neg_mem_pairingRootFinset : ∀ β ∈ pairingRootFinset P, -β ∈ pairingRootFinset P := by
  intro β hβ
  obtain ⟨i, rfl⟩ := (mem_pairingRootFinset P).1 hβ
  exact (mem_pairingRootFinset P).2 ⟨P.reflectionPerm i i, by
    rw [P.root_reflectionPerm, P.reflection_apply_self]⟩

/-- For Galois-compatible actions, the roots are stable under every `σ_w`, `w ∈ W`. -/
theorem weil_mem_pairingRootFinset {W : Type u} [Group W] {Γ : Type v} [Group Γ] (q : W →* Γ)
    {ρX : Representation ℤ Γ X} {ρY : Representation ℤ Γ Y} (hP : IsGaloisRootPairing ρX ρY P) :
    ∀ w, ∀ β ∈ pairingRootFinset P, ρX (q w) β ∈ pairingRootFinset P := by
  intro w β hβ
  obtain ⟨i, rfl⟩ := (mem_pairingRootFinset P).1 hβ
  obtain ⟨i', hi', -⟩ := hP.root (q w) i
  exact (mem_pairingRootFinset P).2 ⟨i', hi'.symm⟩

/-- A vector of the monoid cone of a linearly independent finite family whose negative also lies
in the cone vanishes. -/
theorem eq_zero_of_mem_cone_of_neg_mem {J N : Type*} [AddCommGroup N] {f : J → N}
    {s : Finset J} (hf : LinearIndepOn ℤ f (s : Set J)) {y : N}
    (hy : y ∈ AddSubmonoid.closure (f '' s)) (hn : -y ∈ AddSubmonoid.closure (f '' s)) :
    y = 0 := by
  rw [← Submodule.span_nat_eq_addSubmonoidClosure, Submodule.mem_toAddSubmonoid,
    Fintype.mem_span_image_iff_exists_fun] at hy hn
  obtain ⟨c, hc⟩ := hy
  obtain ⟨d, hd⟩ := hn
  have hsum : ∑ i, ((c i : ℤ) + (d i : ℤ)) • f i = 0 := by
    simp only [add_smul, Finset.sum_add_distrib, natCast_zsmul]
    rw [hc, hd, add_neg_cancel]
  have hz := Fintype.linearIndependent_iff.mp hf _ hsum
  rw [← hc]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi : c i + d i = 0 := by have := hz i; omega
  rw [show c i = 0 by omega, zero_smul]

/-- The gauge `basePositive P b` of a base is a gauge on the roots: exactly one of `β` and `-β`
has its coroot in the positive cone of the simple coroots. -/
theorem basePositive_neg_iff (b : P.Base) :
    ∀ β ∈ pairingRootFinset P, basePositive P b (-β) ↔ ¬ basePositive P b β := by
  intro β hβ
  obtain ⟨k, rfl⟩ := (mem_pairingRootFinset P).1 hβ
  have hneg : ∀ l, P.root l = -P.root k → P.coroot l = -P.coroot k := fun l h => by
    rw [P.coroot_eq_neg_iff]
    exact P.root_eq_neg_iff.mp h
  constructor
  · rintro ⟨l, hl, hc⟩ ⟨l', hl', hc'⟩
    rw [P.root.injective hl'] at hc'
    rw [hneg l hl] at hc
    exact P.ne_zero' k (eq_zero_of_mem_cone_of_neg_mem b.linearIndepOn_coroot hc' hc)
  · intro h
    rcases b.coroot_mem_or_neg_mem k with hk | hk
    · exact absurd ⟨k, rfl, hk⟩ h
    · refine ⟨P.reflectionPerm k k, ?_, ?_⟩
      · rw [P.root_reflectionPerm, P.reflection_apply_self]
      · rw [P.coroot_reflectionPerm, P.coreflection_apply_self]
        exact hk

/-- **LS Lemma 2.5.A for a root pairing.** For the roots of a root pairing with
Galois-compatible actions and the gauge of a base `b`, the coboundary of the χ-data cochain is
`t_p` for `p = basePositive P b`. -/
theorem chiCochainCoboundary_basePositive {W : Type u} [Group W] {Γ : Type v} [Group Γ]
    (q : W →* Γ) (b : P.Base) {ρX : Representation ℤ Γ X} {ρY : Representation ℤ Γ Y}
    (hP : IsGaloisRootPairing ρX ρY P) {χ : X → W → ℂˣ}
    (hχ : IsWeilChiDatum q ρX (pairingRootFinset P) χ) {Λ : Finset X} {S : X → Finset W}
    {v₀ v₁ : X → W} (hc : IsChiChoice q ρX (pairingRootFinset P) Λ S v₀ v₁) (v w : W) :
    chiCochain q ρX P.toLinearMap (pairingRootFinset P) χ (basePositive P b) Λ S v₀ v₁ v *
        dualAct q ρY v
          (chiCochain q ρX P.toLinearMap (pairingRootFinset P) χ (basePositive P b) Λ S v₀ v₁ w) *
        (chiCochain q ρX P.toLinearMap (pairingRootFinset P) χ (basePositive P b) Λ S v₀ v₁
          (v * w))⁻¹ =
      gaugeTwoCocycle ρX P.toLinearMap (pairingRootFinset P) (basePositive P b) (q v) (q w) :=
  chiCochainCoboundary W Γ q X Y ρX ρY P.toLinearMap hP.pairing (pairingRootFinset P)
    (weil_mem_pairingRootFinset P q hP) (neg_mem_pairingRootFinset P) χ hχ Λ S v₀ v₁ hc
    (basePositive P b) (basePositive_neg_iff P b) v w

end PairingRoots

end ChiCochainCoboundary

end Langlands.Endoscopy.TransferFactor
