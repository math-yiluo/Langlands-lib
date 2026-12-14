import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.GroupTheory.Index

/-! # The power map between torus quotients -/

namespace Langlands.KazhdanPatterson

/-- The power map followed by lifting modulo a subgroup containing the kernel.
Its image index can be computed entirely in the underlying abelian group. -/
def KPTorusPowerQuotientStatement : Prop :=
  ∀ {T B : Type} [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T]
    [Group B] [TopologicalSpace B] (π : B →* T) (W : Subgroup T) (Z : Subgroup B)
    [Z.Normal] (n : ℕ), Continuous π → IsOpenMap π → Function.Surjective π → π.ker ≤ Z →
    (∀ t ∈ W, t ^ n ∈ Z.map π) →
    ∃ φ : (T ⧸ W) →* (B ⧸ Z), Continuous φ ∧
      (∀ (t : T) (b : B), π b = t ^ n → φ (QuotientGroup.mk t) = QuotientGroup.mk b) ∧
      (∀ b : B, QuotientGroup.mk b ∈ φ.range ↔ π b ∈ (powMonoidHom n).range ⊔ Z.map π) ∧
      φ.range.index = ((powMonoidHom (α := T) n).range ⊔ Z.map π).index

theorem kpTorusPowerQuotient : KPTorusPowerQuotientStatement := by
  intro T B _ _ _ _ _ π W Z _ n hc ho hs hk hw
  let q := QuotientGroup.mk' Z
  have hq : π.ker ≤ q.ker := by rwa [QuotientGroup.ker_mk']
  let j := π.liftOfSurjective hs ⟨q, hq⟩
  have hj (b : B) : j (π b) = q b :=
    π.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hs) ⟨q, hq⟩ b
  have hjc : Continuous j := by
    rw [(ho.isQuotientMap hc hs).continuous_iff, show j ∘ π = q from funext hj]
    exact QuotientGroup.continuous_mk
  have hjs : Function.Surjective j := by
    intro y
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective Z y
    exact ⟨π b, hj b⟩
  have hjk : j.ker = Z.map π := by
    ext t
    constructor
    · obtain ⟨b, rfl⟩ := hs t
      rw [MonoidHom.mem_ker, hj]
      exact fun h => ⟨b, (QuotientGroup.eq_one_iff _).mp h, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      rw [MonoidHom.mem_ker, hj]
      exact (QuotientGroup.eq_one_iff _).mpr hb
  let p := powMonoidHom (α := T) n
  have hd : W ≤ (j.comp p).ker := by
    intro t ht
    have h := hw t ht
    rw [← hjk] at h
    exact h
  let φ := QuotientGroup.lift W (j.comp p) hd
  have hr : φ.range = p.range.map j := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨t, rfl⟩ := QuotientGroup.mk'_surjective W x
      exact ⟨p t, ⟨t, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨QuotientGroup.mk t, rfl⟩
  have hr' : φ.range.comap j = p.range ⊔ Z.map π := by
    rw [hr, Subgroup.comap_map_eq, hjk]
  refine ⟨φ, ?_, ?_, ?_, ?_⟩
  · rw [(QuotientGroup.isQuotientMap_mk W).continuous_iff]
    exact hjc.comp (continuous_pow n)
  · intro t b hb
    change j (t ^ n) = q b
    rw [← hb, hj]
  · intro b
    change q b ∈ φ.range ↔ π b ∈ p.range ⊔ Z.map π
    rw [← hr', Subgroup.mem_comap, hj]
  · rw [← Subgroup.index_comap_of_surjective φ.range hjs, hr']

end Langlands.KazhdanPatterson
