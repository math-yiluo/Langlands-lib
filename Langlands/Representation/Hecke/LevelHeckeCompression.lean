import Langlands.BushnellKutzko.TypeJacquetCompression
import Langlands.Shimura.LevelHeckeAverage

/-! # Normalized double cosets and compression

Dividing the double coset indicator by the left coset count
`[K : K ∩ gKg⁻¹]` gives an operator that acts by compression.
An Iwahori factorization then controls powers of this Hecke element.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.LevelHecke

open Langlands.Induction Langlands.Jacquet

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The double coset indicator divided by the number of left cosets in the double coset. -/
def normalizedDoubleCoset (K : CompactOpenLevel G) (g : G) : LevelHeckeAlgebra ℂ K.subgroup :=
  (Fintype.card (HeckeCosets K K g) : ℂ)⁻¹ • doubleCoset K g

/-- A normalized double coset acts on fixed vectors by translating and averaging. -/
theorem normalizedDoubleCoset_smul {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (hρ : IsSmooth ρ) (K : CompactOpenLevel G) (g : G)
    (v : fixedVectors ρ K.subgroup) :
    (normalizedDoubleCoset K g • v).1 = compressionMap ρ hρ K.openSubgroup K.isCompact g v := by
  have h := averageMap_apply_eq_doubleCoset_smul ρ hρ K g v
  change (((Fintype.card (HeckeCosets K K g) : ℂ)⁻¹ •
    (doubleCoset K g : LevelHeckeAlgebra ℂ K.subgroup)) • v).1 = _
  rw [smul_assoc]
  exact h.symm

/-- A factorization of the middle level by the two contracting directions makes the
normalized double cosets multiply to the normalized coset of the product. -/
theorem normalizedDoubleCoset_mul_of_factor (K : CompactOpenLevel G) (g h : G)
    (hfactor : ∀ k ∈ K.subgroup, ∃ u l : G, k = u * l ∧
      g * u * g⁻¹ ∈ K.subgroup ∧ h⁻¹ * l * h ∈ K.subgroup) :
    normalizedDoubleCoset K g * normalizedDoubleCoset K h = normalizedDoubleCoset K (g * h) := by
  let ρ := permRep ℂ K.subgroup
  have hρ : IsSmooth ρ := isSmooth_permutation K.subgroup K.openSubgroup.isOpen
  let v : fixedVectors ρ K.subgroup := unitElement K.subgroup
  suffices (normalizedDoubleCoset K g * normalizedDoubleCoset K h) * 1 =
      normalizedDoubleCoset K (g * h) * 1 by simpa only [mul_one] using this
  apply Subtype.ext
  change ((normalizedDoubleCoset K g * normalizedDoubleCoset K h) • v).1 =
    (normalizedDoubleCoset K (g * h) • v).1
  rw [mul_smul, normalizedDoubleCoset_smul ρ hρ, normalizedDoubleCoset_smul ρ hρ,
    normalizedDoubleCoset_smul ρ hρ]
  exact compressionMap_mul_of_factor ρ hρ K.openSubgroup K.isCompact g h hfactor v.1 v.2

/-- Under Iwahori contraction, all positive powers are supported on the single double
coset of the corresponding group power. -/
theorem normalizedDoubleCoset_pow_of_iwahori (K : CompactOpenLevel G)
    {N M Nbar : Subgroup G} {g : G}
    (hg : IsIwahoriContraction K.openSubgroup N M Nbar g) {m : ℕ} (hm : 0 < m) :
    normalizedDoubleCoset K g ^ m = normalizedDoubleCoset K (g ^ m) := by
  have hp (r : ℕ) :
      normalizedDoubleCoset K g ^ (r + 1) = normalizedDoubleCoset K (g ^ (r + 1)) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ (normalizedDoubleCoset K g) (r + 1), ih, pow_succ g (r + 1)]
      apply normalizedDoubleCoset_mul_of_factor
      intro k hk
      obtain ⟨l, hl, b, hb, u, hu, hfac⟩ := hg.factor k⁻¹ (K.subgroup.inv_mem hk)
      refine ⟨u⁻¹, b⁻¹ * l⁻¹, ?_, (hg.upper_pow _ _ (inv_mem hu)).1, ?_⟩
      · have h := congrArg (fun x : G => x⁻¹) hfac
        simpa only [inv_inv, mul_inv_rev, mul_assoc] using h
      · rw [show g⁻¹ * (b⁻¹ * l⁻¹) * g = (g⁻¹ * b⁻¹ * g) * (g⁻¹ * l⁻¹ * g) by group]
        exact K.subgroup.mul_mem (hg.levi _ (inv_mem hb)).1 (hg.lower _ (inv_mem hl)).1
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  simpa only [Nat.add_comm 1 r] using hp r

end Langlands.Shimura.LevelHecke
