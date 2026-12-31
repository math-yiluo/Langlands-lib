import Langlands.Endoscopy.GenericIntertwining.LeviCoordinates
import Langlands.Endoscopy.GenericIntertwining.RadicalHeight

/-! # Heights detected by characters on a common overgroup -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining
open ClassicalTits ClassicalWeight ArthurNormalization

private theorem trivial_on_compact {B : Type*} [Group B] [TopologicalSpace B]
    (φ : B →* Multiplicative ℤ) (hc : Continuous φ) (V : Subgroup B)
    (hv : IsCompact (V : Set B)) {g : B} (hg : g ∈ V) : φ g = 1 := by
  rw [← isOfFinOrder_iff_eq_one, ← finite_powers]
  apply (hv.image hc).finite_of_discrete.subset
  intro y hy
  obtain ⟨m, rfl⟩ := (Submonoid.mem_powers_iff y (φ g)).mp hy
  exact ⟨g ^ m, V.pow_mem hg m, map_pow φ g m⟩

variable {G : Type*} [Group G] [TopologicalSpace G] {H M K : Subgroup G}
    {Q R : LeviParabolic M}

private theorem trivial_on_radical (φ : H →* Multiplicative ℤ) (hc : Continuous φ)
    {N : Subgroup G} (hN : Jacquet.Localization.IsLimitOfCompactSubgroups N)
    (hle : N ≤ H) (n : N) : φ (Subgroup.inclusion hle n) = 1 := by
  obtain ⟨V, hv, hn⟩ := hN {n} isCompact_singleton
  exact trivial_on_compact (φ.comp (Subgroup.inclusion hle))
    (hc.comp (continuous_subtype_val.subtype_mk _)) V hv (hn rfl)

namespace LeviParabolic

/-- Extend an integer-valued character of the Levi to a closed subgroup
containing both parabolics. The condition only specifies values on the Levi. -/
def HeightExtension (Q R : LeviParabolic M) (f : M → ℤ) : Prop :=
  ∃ H : Subgroup G, IsClosed (H : Set G) ∧ ∃ hQ : Q.P ≤ H, R.P ≤ H ∧
    ∃ φ : H →* Multiplicative ℤ, Continuous φ ∧
      ∀ m : M, (φ (Subgroup.inclusion (Q.split.levi_le.trans hQ) m)).toAdd = f m

variable {ι : Type*} {A : M →* Multiplicative (ι → ℤ)}

/-- The Levi component of any Iwasawa decomposition of a target unipotent
lies in the kernel of every extended character. -/
theorem HeightExtension.vanish {f : M → ℤ} (he : Q.HeightExtension R f)
    (hq : Jacquet.Localization.IsLimitOfCompactSubgroups Q.N)
    (hr : Jacquet.Localization.IsLimitOfCompactSubgroups R.N)
    (d : Q.HeightData K A) (p : Q.P) {k : G} (hk : k ∈ K) (hn : p.val * k ∈ R.N) :
    f (Q.split.projection p) = 0 := by
  obtain ⟨H, hH, hQ, hR, φ, hc, hφ⟩ := he
  have hp := hQ p.property
  have hn' := (R.split.unipotent_le.trans hR) hn
  have hk' : k ∈ H := (H.mul_mem_cancel_left hp).mp hn'
  have hk₀ : φ ⟨k, hk'⟩ = 1 := by
    have hclosed : Topology.IsClosedEmbedding (Subtype.val : H → G) := .subtypeVal hH
    exact trivial_on_compact φ hc (K.subgroupOf H) (hclosed.isCompact_preimage d.compact) hk
  have hp₀ : φ ⟨p.val, hp⟩ = 1 := by
    have ht := trivial_on_radical φ hc hr (R.split.unipotent_le.trans hR) ⟨_, hn⟩
    change φ (⟨p.val, hp⟩ * ⟨k, hk'⟩) = 1 at ht
    rwa [map_mul, hk₀, mul_one] at ht
  have hm := trivial_on_radical φ hc hq (Q.split.unipotent_le.trans hQ)
    ⟨_, Q.split.projection_inv_mul_mem p⟩
  change φ ((Subgroup.inclusion (Q.split.levi_le.trans hQ) (Q.split.projection p))⁻¹ *
    ⟨p.val, hp⟩) = 1 at hm
  rw [map_mul, map_inv, hp₀, mul_one, inv_eq_one] at hm
  rw [← hφ, hm]
  rfl

variable {kind : Kind} {n : ℕ} {k : Type*} [Field k] {U : Frame kind n k G}
    {L : Levi kind n} {T : Subgroup G} {α : Weight n} {wt : ι → Lattice n}

/-- Extension only for two-term integral combinations which are central
in the separating Levi. -/
def ExtendsCentral (Q R : LeviParabolic M) (A : M →* Multiplicative (ι → ℤ))
    (U : Frame kind n k G) (T : Subgroup G) (wt : ι → Lattice n) : Prop :=
  ∀ (i j : ι) (b c : ℤ), CentralIn U T (b • wt j - c • wt i) →
    Q.HeightExtension R (fun m => b * (A m).toAdd j - c * (A m).toAdd i)

theorem ExtendsCentral.radicalHeight [LocallyCompactSpace G] [NonarchimedeanGroup G] [Fintype ι]
    (he : Q.ExtendsCentral R A U T wt)
    (hq : Jacquet.Localization.IsLimitOfCompactSubgroups Q.N)
    (hr : Jacquet.Localization.IsLimitOfCompactSubgroups R.N)
    (d : Q.HeightData K A) (hc : CentralCoordinate U L T α) (hw : ∀ i, wt i ∈ L.splitCenter)
    {v : ι → ℂ} (hv : blockExponent wt α v ≠ 0) :
    d.RadicalHeight R (wallProjection (α ∘ wt) v) := by
  intro n hn s hs
  have rel (i j : ι) : α (wt i) * (d.level n).toAdd j = α (wt j) * (d.level n).toAdd i := by
    obtain ⟨p, hp, k, hk, rfl⟩ := d.iwasawa n
    rw [d.level_mul ⟨p, hp⟩ hk]
    exact sub_eq_zero.mp ((he i j _ _ (hc.combination hw i j)).vanish hq hr d ⟨p, hp⟩ hk hn)
  have h := wallProjection.preserves (a := α ∘ wt) (b := (d.level n).toAdd) (d := v) hv rel s
  rw [← h, hs]
  simp

end LeviParabolic
end Langlands.Endoscopy.GenericIntertwining
