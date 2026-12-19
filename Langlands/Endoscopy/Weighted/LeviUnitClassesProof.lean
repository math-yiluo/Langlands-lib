import Langlands.Endoscopy.Weighted.LeviUnitClasses

/-! # Proof that Levi elements meeting the twisted unit coset do so in the Levi

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4 (1), p. 153.
-/

namespace Langlands.Endoscopy.Weighted

universe u v

namespace LeviUnitClassesProof

variable {G : Type u} {X : Type v} [Group G] (B : TwistedSpace G X)

/-- Conjugating `a·origin` by `x`, when `origin·x = h·origin`. -/
theorem conj_left_eq {origin : X} {x h : G} (hx : B.right origin x = B.left h origin)
    (a : G) : B.conj x (B.left a origin) = B.left (x⁻¹ * a * h) origin := by
  rw [TwistedSpace.conj, ← B.mul_left, B.commute, hx, ← B.mul_left]

/-- The coset `H·origin` is stable under conjugation by `H` when `origin`
normalizes `H`. -/
theorem conj_mem {H : Subgroup G} {origin : X}
    (hH : B.right origin '' (H : Set G) ⊆ twistedCoset B H origin) {x : G} (hx : x ∈ H)
    {p : X} (hp : p ∈ twistedCoset B H origin) : B.conj x p ∈ twistedCoset B H origin := by
  obtain ⟨a, ha, rfl⟩ := hp
  obtain ⟨h, hh, hxh⟩ := hH ⟨x, hx, rfl⟩
  exact ⟨x⁻¹ * a * h, H.mul_mem (H.mul_mem (H.inv_mem hx) ha) hh,
    (conj_left_eq B hxh.symm a).symm⟩

end LeviUnitClassesProof

open LeviUnitClassesProof in
/-- W4 §5.4 (1): if the `G`-class of `δ` meets `K̃`, then the `M`-class of
`δ₀` meets `K̃_M`. -/
theorem leviUnitClassStatement_holds : LeviUnitClassStatement.{u, v} := by
  intro G X _ B K U M origin hK hU hM hMU hIw hgood δ δ₀ hδ₀ hpp hδ
  obtain ⟨g, hg⟩ := hδ
  have hg₀ := hpp g hg
  -- Iwasawa decomposition of `g⁻¹`.
  obtain ⟨k, hk, u, hu, m, hm, hgi⟩ := hIw g⁻¹
  have hg' : g = m⁻¹ * u⁻¹ * k⁻¹ := by
    rw [← inv_inv g, hgi]
    group
  -- `m δ₀ m⁻¹ = m'·origin` with `m' ∈ M`.
  obtain ⟨m', hm', hδ'⟩ := conj_mem B hM (M.inv_mem hm) hδ₀
  have hδ'' : B.left m' origin = B.conj m⁻¹ δ₀ := hδ'
  have hconj : B.conj k (B.conj g δ₀) = B.conj u⁻¹ (B.left m' origin) := by
    rw [← B.conj_mul, hg', show m⁻¹ * u⁻¹ * k⁻¹ * k = m⁻¹ * u⁻¹ by group, B.conj_mul, ← hδ'']
  -- `u (m'·origin) u⁻¹ ∈ K̃`, and it equals `(u m' u₂)·origin`.
  have h1 := conj_mem B hK hk hg₀
  rw [hconj] at h1
  obtain ⟨u₂, hu₂, hu₂eq⟩ := hU ⟨u⁻¹, U.inv_mem hu, rfl⟩
  rw [conj_left_eq B hu₂eq.symm m'] at h1
  obtain ⟨k₃, hk₃, hk₃eq⟩ := h1
  have hk₃' : k₃ = u⁻¹⁻¹ * m' * u₂ := (B.left_bijective origin).1 hk₃eq
  -- Good position applied to `u m' u₂ = (u · m' u₂ m'⁻¹) · m'`.
  have hfactor : u⁻¹⁻¹ * m' * u₂ = (u⁻¹⁻¹ * (m' * u₂ * m'⁻¹)) * m' := by group
  have hm'K : m' ∈ K := by
    refine hgood _ (U.mul_mem (U.inv_mem (U.inv_mem hu)) (hMU m' hm' u₂ hu₂)) m' hm' ?_
    rw [← hfactor, ← hk₃']
    exact hk₃
  exact ⟨m⁻¹, M.inv_mem hm, m', Subgroup.mem_inf.mpr ⟨hm'K, hm'⟩, hδ'⟩

end Langlands.Endoscopy.Weighted
