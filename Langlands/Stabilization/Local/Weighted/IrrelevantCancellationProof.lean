import Langlands.Stabilization.Local.Weighted.IrrelevantCancellationStatement
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Transition cancellation near the support of an irrelevant induction

This module proves `IrrelevantCancellationLaws`: the lifting of characters of
the norm quotient used at the end of Mœglin–Waldspurger, vol. 1, II.1.14(iii),
p. 256 (26), and the vanishing of the coset sum (10), derived from the
nontrivial characters of (22) in the two cases recorded by `DetectsSupport`.
-/

open Filter Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Stabilization.Local.Weighted

variable {J : Type*} [Group J]

/-- In both cases of `DetectsSupport`, near the support the character `χ i` is
nontrivial on `J`. In the second case the nontrivial character of `J` is the
lift of a character of `N` that is nontrivial at the obstruction `b i`. -/
theorem DetectsSupport.nontrivial {I : Type*} {L : Filter I} {χ : I → J →* ℂˣ}
    (h : DetectsSupport L χ) : ∀ᶠ i in L, ∃ j, χ i j ≠ 1 := by
  rcases h with ⟨hJ, hf⟩ | ⟨N, _, _, b, q, hq, hb⟩
  · obtain ⟨j, hj⟩ := exists_ne (1 : J)
    filter_upwards [hf] with i hi
    exact ⟨j, fun he => hj (hi (he.trans (map_one (χ i)).symm))⟩
  · filter_upwards [hb] with i hi
    obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity N ℂ hi.1
    obtain ⟨j, rfl⟩ := hq φ
    exact ⟨j, (hi.2 j).trans_ne hφ⟩

variable [Fintype J]

/-- The sum of a nontrivial character over a finite group vanishes. -/
private theorem character_sum (χ : J →* ℂˣ) (h : ∃ j, χ j ≠ 1) :
    ∑ j, (χ j : ℂ) = 0 := by
  obtain ⟨a, ha⟩ := h
  have he : (χ a : ℂ) * ∑ j, (χ j : ℂ) = 1 * ∑ j, (χ j : ℂ) := by
    rw [one_mul, Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft a) _ _ (fun j => by simp)
  exact (mul_eq_mul_right_iff.mp he).resolve_left (fun h => ha (Units.ext h))

/-- If `σ j` is a transition of the local distribution `δ` with phase
`χ i (j * a)` for every `j` in the finite group `J`, then the `σ j` sum to
zero. -/
theorem sum_transitions {A : Tests} {L : Filter A.Index} {δ : Dist A} (hδ : δ ∈ geometricAt A L)
    {χ : A.Index → J →* ℂˣ} (hd : DetectsSupport L χ) (σ : J → Dist A) (a : J)
    (hσ : ∀ j, TransitionAt A L δ (σ j) (fun i => χ i (j * a))) : ∑ j, σ j = 0 := by
  apply LinearMap.ext
  intro f
  choose g hg he using fun j => hσ j f
  rw [LinearMap.sum_apply, LinearMap.zero_apply]
  simp only [hg]
  rw [← map_sum]
  apply (Submodule.mem_dualAnnihilator (W := vanishing A L) δ).mp hδ
  change ∀ᶠ i in L, A.eval i (∑ j, g j) = 0
  filter_upwards [eventually_all.mpr he, hd.nontrivial] with i hi hn
  rw [map_sum]
  simp only [hi, map_mul, Units.val_mul, ← Finset.sum_mul, character_sum (χ i) hn, zero_mul]

/-- The coset sum (10) of MW II.1.14(iii) vanishes. -/
theorem IrrelevantCoset.sum_eq_zero {Z : Type*} [Group Z] [Fintype Z]
    {V : Type*} [AddCommGroup V] [Module ℂ V] {Y : Z → V}
    (h : IrrelevantCoset Y) : ∑ z, Y z = 0 := by
  obtain ⟨P, _, K, _, _, π, q, A, L, δ, χ, σ, S, hπ, hq, hδ, hd, ht, hy⟩ := h
  choose s hs using hq
  have hz (z : Z) : ∑ j, Y (π (s j) * z) = 0 := by
    obtain ⟨x, rfl⟩ := hπ z
    have hh : ∑ j, σ (s j * x) = 0 := by
      refine sum_transitions hδ hd _ (q x) fun j => ?_
      simpa only [map_mul, hs] using ht (s j * x)
    simp only [← map_mul, hy, ← map_sum, hh, map_zero]
  have hall : ∑ _j : K, ∑ z, Y z = 0 := by
    calc
      _ = ∑ j, ∑ z, Y (π (s j) * z) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        exact (Equiv.sum_comp (Equiv.mulLeft (π (s j))) Y).symm
      _ = 0 := by rw [Finset.sum_comm]; simp only [hz, Finset.sum_const_zero]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ] at hall
  exact (smul_eq_zero.mp hall).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- The lifting argument for (26) and the cancellation (10) of MW II.1.14(iii). -/
theorem irrelevantCancellationLaws : IrrelevantCancellationLaws := by
  refine ⟨?_, fun _ _ _ _ _ _ _ h => h.sum_eq_zero⟩
  intro P _ R _ T _ N _ q ρ d M L hq hd hρ φ
  obtain ⟨x, rfl⟩ := hq φ
  obtain ⟨a, ha, _, ⟨k, hk, rfl⟩, he⟩ :=
    Subgroup.mem_sup.mp (hd (show d x ∈ d.range from ⟨x, rfl⟩))
  have hm : d (x * k⁻¹) ∈ M ⊔ L := by
    rw [map_mul, map_inv, ← he, mul_inv_cancel_right]
    exact ha
  obtain ⟨y, hy⟩ := hρ _ hm
  refine ⟨y, ?_⟩
  rw [MonoidHom.comp_apply, hy, map_mul, map_inv, show q k = 1 from hk]
  ext n
  simp

end Langlands.Stabilization.Local.Weighted
