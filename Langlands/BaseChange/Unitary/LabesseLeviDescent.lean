import Langlands.BaseChange.Unitary.SaturatedOrbitMass
import Langlands.BaseChange.Unitary.UnramifiedSimilitude

/-! # Labesse's descent to the Levi from a boundedness criterion -/

noncomputable section

namespace Langlands.BaseChange.Unitary

section Bounded

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Every element whose conjugates by all powers of `t` and of `t⁻¹` stay in one compact
set lies in `M`. -/
def BoundedConjugatesInLevi (M : Subgroup G) (t : G) : Prop :=
  ∀ y : G, ∀ Q : Set G, IsCompact Q →
    (∀ k : ℕ, t ^ k * y * (t ^ k)⁻¹ ∈ Q ∧ (t ^ k)⁻¹ * y * t ^ k ∈ Q) → y ∈ M

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem conj_pow_eq {y x z : G} (h : y⁻¹ * x * y = z) (k : ℕ) :
    y⁻¹ * x ^ k * y = z ^ k := by
  have := conj_pow (a := y⁻¹) (b := x) (i := k)
  rw [inv_inv] at this
  rw [← this, h]

/-- Labesse's Lemma 1 for ordinary conjugation: if `t` commutes with `M` and the boundedness
criterion holds, conjugations between elements of `(K ∩ M) t` lie in `M`. -/
theorem leviDescent_id_of_bounded {K M : Subgroup G} {t : G}
    (hKM : IsCompact ((K ⊓ M : Subgroup G) : Set G)) (ht : ∀ z ∈ M, z * t = t * z)
    (hB : BoundedConjugatesInLevi M t) : LeviDescent (MonoidHom.id G) K M t := by
  intro y m₁ m₂ hm₁ hm₂ h
  let KM := ((K ⊓ M : Subgroup G) : Set G)
  let Q := (fun p : G × G => p.1 * y * p.2) '' (KM ×ˢ KM)
  have hQ : IsCompact Q := (hKM.prod hKM).image (by fun_prop)
  refine hB y Q hQ fun k => ?_
  have hc₁ : Commute m₁ t := ht m₁ hm₁.2
  have hc₂ : Commute m₂ t := ht m₂ hm₂.2
  have hE : y⁻¹ * (m₁ * t) ^ k * y = (m₂ * t) ^ k := conj_pow_eq h k
  rw [hc₁.mul_pow, hc₂.mul_pow] at hE
  set a := m₁ ^ k
  set b := m₂ ^ k
  set T := t ^ k
  have E : a * T * y = y * b * T := by
    calc a * T * y = y * (y⁻¹ * (a * T) * y) := by group
      _ = y * b * T := by rw [hE, mul_assoc]
  have haT : a * T = T * a := (hc₁.pow_pow k k).eq
  have hbT : T * b = b * T := (hc₂.pow_pow k k).eq.symm
  have ha : a ∈ K ⊓ M := pow_mem hm₁ k
  have hb : b ∈ K ⊓ M := pow_mem hm₂ k
  constructor
  · refine ⟨(a⁻¹, b), ⟨inv_mem ha, hb⟩, ?_⟩
    change a⁻¹ * y * b = T * y * T⁻¹
    calc a⁻¹ * y * b = a⁻¹ * (y * b * T) * T⁻¹ := by group
      _ = a⁻¹ * (a * T * y) * T⁻¹ := by rw [E]
      _ = T * y * T⁻¹ := by group
  · refine ⟨(a, b⁻¹), ⟨ha, inv_mem hb⟩, ?_⟩
    change a * y * b⁻¹ = T⁻¹ * y * T
    calc a * y * b⁻¹ = T⁻¹ * (T * a * y) * b⁻¹ := by group
      _ = T⁻¹ * (a * T * y) * b⁻¹ := by rw [haT]
      _ = T⁻¹ * (y * b * T) * b⁻¹ := by rw [E]
      _ = T⁻¹ * (y * (T * b)) * b⁻¹ := by rw [hbT]; group
      _ = T⁻¹ * y * T := by group

end Bounded

section Twisted

variable {G : Type*} [Group G] (σ : MulAut G)

theorem mulAut_pow_mem {M : Subgroup G} (hσM : ∀ z ∈ M, σ z ∈ M) (d : ℕ) {z : G}
    (hz : z ∈ M) : (σ ^ d) z ∈ M := by
  induction d with
  | zero => simpa using hz
  | succ d ih => rw [pow_succ', MulAut.mul_apply]; exact hσM _ ih

theorem orderedNorm_mem {M : Subgroup G} (hσM : ∀ z ∈ M, σ z ∈ M) (d : ℕ) {z : G}
    (hz : z ∈ M) : orderedNorm σ d z ∈ M := by
  induction d with
  | zero => exact M.one_mem
  | succ d ih => rw [orderedNorm_succ]; exact M.mul_mem ih (mulAut_pow_mem σ hσM d hz)

/-- If `σ` preserves `M` in both directions, every translate `σ ^ d u` of an element `u`
central in `M` is central in `M`. -/
theorem commute_mulAut_pow_apply {M : Subgroup G} (hσM' : ∀ z ∈ M, σ⁻¹ z ∈ M) {u : G}
    (huM : ∀ z ∈ M, z * u = u * z) (d : ℕ) {z : G} (hz : z ∈ M) :
    z * (σ ^ d) u = (σ ^ d) u * z := by
  have hz' : ((σ ^ d)⁻¹) z ∈ M := by rw [← inv_pow]; exact mulAut_pow_mem σ⁻¹ hσM' d hz
  have hzz : (σ ^ d) (((σ ^ d)⁻¹) z) = z := by
    rw [← MulAut.mul_apply, mul_inv_cancel, MulAut.one_apply]
  rw [← hzz, ← map_mul, ← map_mul, huM _ hz']

theorem commute_orderedNorm {M : Subgroup G} (hσM' : ∀ z ∈ M, σ⁻¹ z ∈ M) {u : G}
    (huM : ∀ z ∈ M, z * u = u * z) (d : ℕ) {z : G} (hz : z ∈ M) :
    z * orderedNorm σ d u = orderedNorm σ d u * z := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [orderedNorm_succ, ← mul_assoc, ih, mul_assoc, commute_mulAut_pow_apply σ hσM' huM d hz,
      mul_assoc]

/-- The ordered norm of `m u` is `N(m) N(u)` when `u` is central in `M`. -/
theorem orderedNorm_mul_central {M : Subgroup G} (hσM : ∀ z ∈ M, σ z ∈ M)
    (hσM' : ∀ z ∈ M, σ⁻¹ z ∈ M) {u : G} (huM : ∀ z ∈ M, z * u = u * z) (d : ℕ) {m : G}
    (hm : m ∈ M) : orderedNorm σ d (m * u) = orderedNorm σ d m * orderedNorm σ d u := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hc := commute_orderedNorm σ hσM' huM d (mulAut_pow_mem σ hσM d hm)
    rw [orderedNorm_succ, orderedNorm_succ, orderedNorm_succ, ih, map_mul, mul_assoc,
      ← mul_assoc (orderedNorm σ d u), ← hc]
    group

/-- Labesse's twisted Lemma 1: taking ordered norms reduces twisted conjugations between
elements of `(K ∩ M) u` to ordinary conjugations between elements of `(K ∩ M) N(u)`. -/
theorem leviDescent_of_orderedNorm {l : ℕ} (hσl : σ ^ l = 1) {K M : Subgroup G} {u : G}
    (hσKM : ∀ z ∈ K ⊓ M, σ z ∈ K ⊓ M) (hσM : ∀ z ∈ M, σ z ∈ M)
    (hσM' : ∀ z ∈ M, σ⁻¹ z ∈ M) (huM : ∀ z ∈ M, z * u = u * z)
    (hD : LeviDescent (MonoidHom.id G) K M (orderedNorm σ l u)) :
    LeviDescent σ.toMonoidHom K M u := by
  intro y m₁ m₂ hm₁ hm₂ h
  have hN := congrArg (orderedNorm σ l) h
  change orderedNorm σ l (y⁻¹ * (m₁ * u) * σ y) = _ at hN
  rw [orderedNorm_twistedConj, hσl, MulAut.one_apply,
    orderedNorm_mul_central σ hσM hσM' huM l hm₁.2,
    orderedNorm_mul_central σ hσM hσM' huM l hm₂.2] at hN
  exact hD y _ _ (orderedNorm_mem σ hσKM l hm₁) (orderedNorm_mem σ hσKM l hm₂) hN

end Twisted

end Langlands.BaseChange.Unitary
