import Langlands.BaseChange.Unitary.SimilitudeFibreShift

/-! # Simultaneous deformation of representatives along the regular torus -/

noncomputable section

set_option autoImplicit false

open Langlands.TraceFormula

namespace Langlands.BaseChange.Unitary

variable {S X Z : Type} [Group S] [Group X] [Group Z] [TopologicalSpace S] [TopologicalSpace X]
  {θ : X →* X} {d : ℕ} {p : S → X → Prop} {R : S → Prop} {g : S}

local notation "C" => twistedCentralizer (MonoidHom.id S)

/-- Continuous transport on each representative, together with the orbit and
stabilizer properties of the resulting sections wherever the base remains regular. -/
structure SimilitudeFibrePatch (θ : X →* X) (d : ℕ) (p : S → X → Prop) (R : S → Prop)
    (g : S) (r : SimilitudeFibreRepresentatives θ (p g)) where
  e : ∀ i, C g ≃ₜ* twistedCentralizer θ (r.point i)
  member : ∀ a : C g, R (a.val ^ d * g) → ∀ i, p (a.val ^ d * g) ((e i a).val * r.point i)
  stabilizer : ∀ a : C g, R (a.val ^ d * g) → ∀ i,
    twistedCentralizer θ ((e i a).val * r.point i) = twistedCentralizer θ (r.point i)
  distinct : ∀ a : C g, R (a.val ^ d * g) → ∀ i j,
    IsTwistedConjugate ⊤ θ ((e i a).val * r.point i) ((e j a).val * r.point j) → i = j
  representatives : ∀ a : C g, R (a.val ^ d * g) →
    ∃ r' : SimilitudeFibreRepresentatives θ (p (a.val ^ d * g)), r'.count = r.count ∧
      ∀ i, ∃ j, r'.point i = (e j a).val * r.point j

/-- A comparison in both directions on each regular fibre supplies a patch
through any given list of representatives. -/
theorem nonempty_similitudeFibrePatch (J : S →* Z) (L : X →* Z) (hL : Function.Injective L)
    (hp : ∀ z, (θ^[d]) z = z)
    (hf : ∀ g u, (∃ c : Z, c⁻¹ * J g * c = L (similitudeOrderedNorm θ d u)) → p g u)
    (hcomm : ∀ g, R g → ∀ x y, Commute x (J g) → Commute y (J g) → Commute x y)
    (ht : ∀ g, R g → ∀ u, p g u → ∃ (e : C g ≃ₜ* twistedCentralizer θ u) (c : Z),
      c⁻¹ * J g * c = L (similitudeOrderedNorm θ d u) ∧
      ∀ a : C g, c⁻¹ * J a.val * c = L (e a).val)
    (hg : R g) (r : SimilitudeFibreRepresentatives θ (p g)) :
    Nonempty (SimilitudeFibrePatch θ d p R g r) := by
  choose e c he using fun i => ht g hg (r.point i) (r.mem_fibre i)
  have hs (a : C g) (i : Fin r.count) : SimilitudeShift θ d J L g a.val (r.point i) (e i a).val :=
    ⟨(e i a).property, c i, (he i).1, (he i).2 a⟩
  have hcg (a : C g) : Commute a.val g := by
    obtain ⟨a, h⟩ := a
    rw [twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff] at h
    exact h
  have hm (a : C g) (i : Fin r.count) : p (a.val ^ d * g) ((e i a).val * r.point i) := by
    obtain ⟨_, z, hz, _⟩ := (hs a i).reverse
    exact hf _ _ ⟨z, hz⟩
  refine ⟨⟨e, fun a _ => hm a, fun a ha i => (hs a i).centralizer_eq hL hp (hcg a)
    (hcomm _ hg) (hcomm _ ha), ?_, ?_⟩⟩
  · intro a ha i j hij
    obtain ⟨z, hz, heq⟩ := hij
    exact r.distinct i j ⟨z, hz, (hs a i).twistedConj_cancel (hs a j) hL hp (hcg a) (hcomm _ ha) heq⟩
  · intro a ha
    apply SimilitudeShift.representatives r (fun i => (e i a).val) (hs a) hL hp (hcg a)
      (hcomm _ hg) (hcomm _ ha) (hm a)
    intro y hy
    obtain ⟨f, z, hz, hfa⟩ := ht _ ha y hy
    have hai : Commute a.val⁻¹ (a.val ^ d * g) :=
      (((Commute.refl a.val).pow_right d).mul_right (hcg a)).inv_left
    let b : C (a.val ^ d * g) := ⟨a.val⁻¹, by
      rw [twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff]; exact hai.eq⟩
    have hb : SimilitudeShift θ d J L (a.val ^ d * g) a.val⁻¹ y (f b).val :=
      ⟨(f b).property, z, hz, hfa b⟩
    refine ⟨(f b).val, ?_, hb⟩
    have hi := hb.reverse
    rw [inv_pow, inv_mul_cancel_left] at hi
    obtain ⟨_, w, hw, _⟩ := hi
    exact hf _ _ ⟨w, hw⟩

end Langlands.BaseChange.Unitary
