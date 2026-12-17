import Langlands.Ngo.Counting.ComponentVolume
import Langlands.Analysis.Local.CompactOpenIndexHaarProof
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Volume comparison by descent and the first isomorphism theorem -/

namespace Langlands.Ngo.Counting

open MeasureTheory MulAction TwistedCoset

universe u v w t

/-- Once the range of the rational map is known, compute the quotient and
its volume factor without reference to the presentation of the group. -/
theorem componentVolume_of_range {H : Type u} [Group H] {P : Type w} [CommGroup P]
    (f : H →* P) (s : P ≃* P) (hf : ∀ p, p ∈ f.range ↔ s p = p)
    {C : Type t} [Group C] (q : P →* C) :
    let N := f.ker
    let B := (q.comp f).ker
    (∃ e : (B ⧸ N.subgroupOf B) ≃ FixedKernel q s,
      ∀ b : B, (e (QuotientGroup.mk b)).val = f b.val) ∧
    N.relIndex B = Nat.card (FixedKernel q s) ∧
    ∀ [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
      (dt : Measure H) [dt.IsHaarMeasure], IsOpen (N : Set H) → IsCompact (B : Set H) →
      Finite (FixedKernel q s) ∧
        (Nat.card (FixedKernel q s) : ℝ) * dt.real (N : Set H) = dt.real (B : Set H) := by
  intro N B
  let g := f.comp B.subtype
  have hg (p : P) : p ∈ g.range ↔ q p = 1 ∧ s p = p := by
    rw [← hf]
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨b.property, b.val, rfl⟩
    · rintro ⟨hp, a, rfl⟩
      exact ⟨⟨a, hp⟩, rfl⟩
  -- The kernel of the restriction `g` is definitionally `N.subgroupOf B`.
  let e : (B ⧸ N.subgroupOf B) ≃ FixedKernel q s :=
    (QuotientGroup.quotientKerEquivRange g).toEquiv.trans (Equiv.subtypeEquivRight hg)
  have hi : N.relIndex B = Nat.card (FixedKernel q s) := Nat.card_congr e
  refine ⟨⟨e, fun _ => rfl⟩, hi, ?_⟩
  intro _ _ _ _ dt _ hN hB
  have hle : N ≤ B := by
    intro a ha
    change f a = 1 at ha
    change q (f a) = 1
    rw [ha, map_one]
  have : (N.subgroupOf B).FiniteIndex := Haar.finiteIndex_subgroupOf_compact_open B N hB hN
  refine ⟨Finite.of_equiv _ e, ?_⟩
  have hr := congrArg ENNReal.toReal
    (Haar.relIndex_mul_measure dt B N hB (Subgroup.isOpen_mono hle hN) hN hle)
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, hi] at hr
  exact hr

/-- Correct a geometric lift by a solution of the Lang equation in the kernel. -/
theorem stabilizer_range_iff_fixed {G : Type u} [Group G] (σ : G ≃* G)
    {X : Type v} [MulAction G X] (x : X) {P : Type w} [CommGroup P]
    (s : P ≃* P) (φ : stabilizer G x →* P) (hs : Function.Surjective φ)
    (he : ∀ a, ∃ d, d.val = σ a.val ∧ φ d = s (φ a))
    (hl : ∀ a ∈ φ.ker, ∃ d ∈ φ.ker, a.val * σ d.val = d.val) (p : P) :
    p ∈ (φ.comp (includeStabilizer σ x)).range ↔ s p = p := by
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨d, hd, e⟩ := he (includeStabilizer σ x a)
    have h : d = includeStabilizer σ x a := Subtype.ext (hd.trans a.val.property)
    exact e.symm.trans (congrArg φ h)
  intro hp
  obtain ⟨a, ha⟩ := hs p
  obtain ⟨b, hb, e⟩ := he a
  have hk : a⁻¹ * b ∈ φ.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, e, ha, hp, inv_mul_cancel]
  obtain ⟨d, hd, h⟩ := hl _ hk
  change a.val⁻¹ * b.val * σ d.val = d.val at h
  rw [hb, mul_assoc, inv_mul_eq_iff_eq_mul] at h
  have hr : (a * d).val ∈ rational σ := by
    change σ (a.val * d.val) = a.val * d.val
    rw [map_mul, h]
  refine ⟨⟨⟨(a * d).val, hr⟩, (a * d).property⟩, ?_⟩
  change φ (a * d) = p
  rw [map_mul, MonoidHom.mem_ker.mp hd, mul_one, ha]

/-- The rational component quotient gives the index and Haar volume factor. -/
theorem componentVolume : ComponentVolumeStatement.{u,v,w,t} := by
  intro G _ σ X _ x P _ s φ hs he hl C _ q
  exact componentVolume_of_range _ s (stabilizer_range_iff_fixed σ x s φ hs he hl) q

end Langlands.Ngo.Counting
