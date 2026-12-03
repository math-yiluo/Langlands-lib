import Langlands.Representation.Archimedean.KoszulFormRestriction
import Langlands.Representation.Archimedean.SpecialUnitaryRegularHarmonicStatement
import Langlands.Representation.Archimedean.SpecialLinearUnitaryTrickStatement

/-!
# Harmonic forms on `𝔭` with regular coefficients for `SU(p, n - p)`

Let `p ≤ n` and `A = {a : Fin n | a < p}` (`upperIndexBlock n p`). The complexified compact
Lie algebra `𝔨 = specialUnitaryCompactLie n p` contains the projected matrix units
`slMatrixUnit n a b` with `a`, `b` in the same block (`slMatrixUnit_mem_specialUnitaryCompactLie`).
The upper and lower projections keep the off-block matrix units in `A × Aᶜ` and `Aᶜ × A`,
respectively, and kill the units in the other off-block (`specialUnitaryUpperBlock_slMatrixUnit`,
`specialUnitaryLowerBlock_slMatrixUnit`).

For an irreducible representation of regular highest weight on a finite-dimensional inner
product space on which `𝔰𝔲(n)` acts by skew-adjoint operators, let `f` be an alternating
`i`-form satisfying the five vanishing hypotheses of `SpecialUnitaryRegularHarmonicStatement`.
It takes values in `isoSum A _ _ r` and in `isoSum Aᶜ _ _ t` on a tuple of off-block matrix units,
where `r + t = i` counts the slots of the tuple in the upper right and the lower left blocks
(`IsRegularWeightFamily.mem_isoSum_of_alternating` for `A` and `Aᶜ`). These two subspaces meet
only in `0` unless `r + t = #A * #Aᶜ = p (n - p)`
(`IsRegularWeightFamily.eq_zero_of_mem_isoSum_compl`). The projected matrix units span
`𝔰𝔩_n(ℂ)`, so `f = 0` when `i ≠ p (n - p)` (`eq_zero_of_specialUnitaryHarmonic`). With Weyl's
unitary trick this gives `SpecialUnitaryRegularHarmonicStatement`
(`specialUnitaryRegularHarmonic_of_unitaryTrick`).
-/

open scoped InnerProductSpace Matrix

set_option autoImplicit false

namespace Langlands.Archimedean

open Finset Function
open LieAlgebra.SpecialLinear (sl)

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ## The blocks of `𝔰𝔲(p, n - p)` -/

section Blocks

variable {n : ℕ} (p : ℕ)

/-- The first block `{a | a < p}` of the indices `Fin n`. -/
def upperIndexBlock (n p : ℕ) : Finset (Fin n) := {a | (a : ℕ) < p}

theorem mem_upperIndexBlock {a : Fin n} : a ∈ upperIndexBlock n p ↔ (a : ℕ) < p := by
  simp [upperIndexBlock]

theorem mem_compl_upperIndexBlock {a : Fin n} : a ∈ (upperIndexBlock n p)ᶜ ↔ p ≤ (a : ℕ) := by
  simp [upperIndexBlock]

theorem card_upperIndexBlock (hp : p ≤ n) : #(upperIndexBlock n p) = p := by
  rw [upperIndexBlock, Fin.card_filter_val_lt, min_eq_right hp]

theorem card_compl_upperIndexBlock (hp : p ≤ n) : #(upperIndexBlock n p)ᶜ = n - p := by
  rw [card_compl, Fintype.card_fin, card_upperIndexBlock p hp]

/-- A matrix unit `E_{ab}` (projected to the trace-zero matrices) with `a` and `b` in the same
block lies in `𝔨 = specialUnitaryCompactLie n p`. -/
theorem slMatrixUnit_mem_specialUnitaryCompactLie {a b : Fin n}
    (h : SameBlock (upperIndexBlock n p) a b) :
    slMatrixUnit n a b ∈ specialUnitaryCompactLie n p := by
  have hs : (if (a : ℕ) < p then (1 : ℂ) else -1) = if (b : ℕ) < p then 1 else -1 := by
    have h' : (a : ℕ) < p ↔ (b : ℕ) < p := by
      simpa only [SameBlock, mem_upperIndexBlock] using h
    by_cases ha : (a : ℕ) < p
    · simp only [ha, h'.mp ha, ↓reduceIte]
    · simp only [ha, mt h'.mpr ha, ↓reduceIte]
  show (slMatrixUnit n a b : Matrix (Fin n) (Fin n) ℂ) * Langlands.Shimura.signatureMatrix n p =
    Langlands.Shimura.signatureMatrix n p * (slMatrixUnit n a b : Matrix (Fin n) (Fin n) ℂ)
  ext u v
  rw [Langlands.Shimura.signatureMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul,
    slMatrixUnit_apply]
  by_cases h1 : u = a ∧ v = b
  · obtain ⟨rfl, rfl⟩ := h1
    rw [hs, mul_comm]
  · by_cases h2 : u = v
    · subst h2
      rw [mul_comm]
    · simp [h1, h2]

/-- The projection onto the upper right block keeps an off-block matrix unit `E_{ab}` with
`a < p ≤ b` and kills one with `b < p ≤ a`. -/
theorem specialUnitaryUpperBlock_slMatrixUnit {a b : Fin n}
    (h : ¬ SameBlock (upperIndexBlock n p) a b) :
    specialUnitaryUpperBlock n p (slMatrixUnit n a b) =
      if a ∈ upperIndexBlock n p ∧ b ∉ upperIndexBlock n p then slMatrixUnit n a b else 0 := by
  have hab : a ≠ b := fun e => h (e ▸ Iff.rfl)
  simp only [SameBlock, mem_upperIndexBlock] at h
  by_cases hc : a ∈ upperIndexBlock n p ∧ b ∉ upperIndexBlock n p
  · rw [ite_eq_left hc]
    simp only [mem_upperIndexBlock, not_lt] at hc
    ext u v
    show (if (u : ℕ) < p ∧ p ≤ (v : ℕ) then (slMatrixUnit n a b : Matrix (Fin n) (Fin n) ℂ) u v
      else 0) = (slMatrixUnit n a b : Matrix (Fin n) (Fin n) ℂ) u v
    rw [val_slMatrixUnit_of_ne hab, Matrix.single_apply]
    by_cases huv : a = u ∧ b = v
    · obtain ⟨rfl, rfl⟩ := huv
      simp [hc]
    · simp [huv]
  · rw [ite_eq_right hc]
    have ha : ¬ (a : ℕ) < p := fun ha =>
      hc ⟨(mem_upperIndexBlock p).mpr ha, fun hb => h ⟨fun _ => (mem_upperIndexBlock p).mp hb,
        fun _ => ha⟩⟩
    ext u v
    show (if (u : ℕ) < p ∧ p ≤ (v : ℕ) then (slMatrixUnit n a b : Matrix (Fin n) (Fin n) ℂ) u v
      else 0) = 0
    rw [val_slMatrixUnit_of_ne hab, Matrix.single_apply]
    by_cases huv : a = u ∧ b = v
    · obtain ⟨rfl, rfl⟩ := huv
      simp [ha]
    · simp [huv]

/-- The projection onto the lower left block keeps an off-block matrix unit `E_{ab}` with
`b < p ≤ a` and kills one with `a < p ≤ b`. -/
theorem specialUnitaryLowerBlock_slMatrixUnit {a b : Fin n}
    (h : ¬ SameBlock (upperIndexBlock n p)ᶜ a b) :
    specialUnitaryLowerBlock n p (slMatrixUnit n a b) =
      if a ∈ (upperIndexBlock n p)ᶜ ∧ b ∉ (upperIndexBlock n p)ᶜ then slMatrixUnit n a b
      else 0 := by
  have hab : a ≠ b := fun e => h (e ▸ Iff.rfl)
  simp only [SameBlock, mem_compl_upperIndexBlock] at h
  by_cases hc : a ∈ (upperIndexBlock n p)ᶜ ∧ b ∉ (upperIndexBlock n p)ᶜ
  · rw [ite_eq_left hc]
    simp only [mem_compl_upperIndexBlock, not_le] at hc
    ext u v
    show (if (v : ℕ) < p ∧ p ≤ (u : ℕ) then (slMatrixUnit n a b : Matrix (Fin n) (Fin n) ℂ) u v
      else 0) = (slMatrixUnit n a b : Matrix (Fin n) (Fin n) ℂ) u v
    rw [val_slMatrixUnit_of_ne hab, Matrix.single_apply]
    by_cases huv : a = u ∧ b = v
    · obtain ⟨rfl, rfl⟩ := huv
      simp [hc]
    · simp [huv]
  · rw [ite_eq_right hc]
    have ha : ¬ p ≤ (a : ℕ) := fun ha =>
      hc ⟨(mem_compl_upperIndexBlock p).mpr ha, fun hb =>
        h ⟨fun _ => (mem_compl_upperIndexBlock p).mp hb, fun _ => ha⟩⟩
    ext u v
    show (if (v : ℕ) < p ∧ p ≤ (u : ℕ) then (slMatrixUnit n a b : Matrix (Fin n) (Fin n) ℂ) u v
      else 0) = 0
    rw [val_slMatrixUnit_of_ne hab, Matrix.single_apply]
    by_cases huv : a = u ∧ b = v
    · obtain ⟨rfl, rfl⟩ := huv
      simp [ha]
    · simp [huv]

end Blocks

/-! ## Alternating forms on the matrix units -/

section MatrixUnitBasis

variable {n i : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- An alternating form on `𝔰𝔩_n(ℂ)` vanishing on all tuples of projected matrix units is zero. -/
theorem AlternatingMap.eq_zero_of_apply_slMatrixUnit (f : sl (Fin n) ℂ [⋀^Fin i]→ₗ[ℂ] M)
    (h : ∀ y : Fin i → Fin n × Fin n, f (fun m => slMatrixUnit n (y m).1 (y m).2) = 0) :
    f = 0 := by
  ext x
  have hx : x = fun m => ∑ α : Fin n × Fin n,
      (x m : Matrix (Fin n) (Fin n) ℂ) α.1 α.2 • slMatrixUnit n α.1 α.2 := by
    funext m
    exact (eq_sum_smul_slMatrixUnit (x m)).trans (Fintype.sum_prod_type'
      (fun a b => (x m : Matrix (Fin n) (Fin n) ℂ) a b • slMatrixUnit n a b)).symm
  show f x = 0
  rw [hx]
  change f.toMultilinearMap _ = 0
  rw [MultilinearMap.map_sum]
  refine sum_eq_zero fun y _ => ?_
  rw [MultilinearMap.map_smul_univ]
  change _ • f _ = 0
  rw [h y, smul_zero]

end MatrixUnitBasis

/-! ## Concentration in degree `p (n - p)` -/

section Concentration

variable {n p : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W]

/-- **Harmonic forms with regular coefficients are concentrated in degree `p (n - p)`**, for a
representation on an inner product space on which `𝔰𝔲(n)` acts by skew-adjoint operators. The
hypotheses on `f` are those of `SpecialUnitaryRegularHarmonicStatement`. -/
theorem eq_zero_of_specialUnitaryHarmonic (hp : p ≤ n)
    (σ : sl (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ W) (hirr : IsIrreducibleLieRepresentation σ)
    (hreg : HasRegularHighestWeight n σ)
    (hσ : ∀ X : sl (Fin n) ℂ,
      (X : Matrix (Fin n) (Fin n) ℂ)ᴴ = -(X : Matrix (Fin n) (Fin n) ℂ) →
        ∀ u w : W, ⟪σ X u, w⟫_ℂ + ⟪u, σ X w⟫_ℂ = 0)
    {i : ℕ} (hi : i ≠ p * (n - p)) (f : sl (Fin n) ℂ [⋀^Fin i]→ₗ[ℂ] W)
    (hk : ∀ (x : Fin i → sl (Fin n) ℂ) (j : Fin i), x j ∈ specialUnitaryCompactLie n p →
      f x = 0)
    (hd : ∀ x : Fin (i + 1) → sl (Fin n) ℂ,
      ∑ j : Fin (i + 1), ((-1 : ℤ) ^ (j : ℕ)) •
        σ (specialUnitaryUpperBlock n p (x j)) (f (Fin.removeNth j x)) = 0)
    (hdbar : ∀ x : Fin (i + 1) → sl (Fin n) ℂ,
      ∑ j : Fin (i + 1), ((-1 : ℤ) ^ (j : ℕ)) •
        σ (specialUnitaryLowerBlock n p (x j)) (f (Fin.removeNth j x)) = 0)
    (hc : ∀ (x : Fin i → sl (Fin n) ℂ) (m : Fin i),
      ∑ a : Fin n, ∑ b : Fin n, (if (a : ℕ) < p ∧ p ≤ (b : ℕ) then
        σ (slMatrixUnit n b a) (f (update x m (slMatrixUnit n a b))) else 0) = 0)
    (hcbar : ∀ (x : Fin i → sl (Fin n) ℂ) (m : Fin i),
      ∑ a : Fin n, ∑ b : Fin n, (if (a : ℕ) < p ∧ p ≤ (b : ℕ) then
        σ (slMatrixUnit n a b) (f (update x m (slMatrixUnit n b a))) else 0) = 0) :
    f = 0 := by
  obtain ⟨c, l, hf⟩ := exists_isRegularWeightFamily σ hirr hreg hσ
  have hc' : ∀ (x : Fin i → sl (Fin n) ℂ) (m : Fin i),
      ∑ a, ∑ b, (if a ∈ upperIndexBlock n p ∧ b ∉ upperIndexBlock n p then
        σ (slMatrixUnit n b a) (f (update x m (slMatrixUnit n a b))) else 0) = 0 := by
    intro x m
    simpa only [mem_upperIndexBlock, not_lt] using hc x m
  have hcbar' : ∀ (x : Fin i → sl (Fin n) ℂ) (m : Fin i),
      ∑ a, ∑ b, (if a ∈ (upperIndexBlock n p)ᶜ ∧ b ∉ (upperIndexBlock n p)ᶜ then
        σ (slMatrixUnit n b a) (f (update x m (slMatrixUnit n a b))) else 0) = 0 := by
    intro x m
    rw [Finset.sum_comm]
    refine Eq.trans (sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_) (hcbar x m)
    refine if_congr ?_ rfl rfl
    simp only [mem_compl_upperIndexBlock, not_le]
    exact and_comm
  refine AlternatingMap.eq_zero_of_apply_slMatrixUnit f fun y => ?_
  by_cases hy : ∃ m, SameBlock (upperIndexBlock n p) (y m).1 (y m).2
  · obtain ⟨m, hm⟩ := hy
    exact hk _ m (slMatrixUnit_mem_specialUnitaryCompactLie p hm)
  push Not at hy
  have h1 := hf.mem_isoSum_of_alternating (upperIndexBlock n p) (specialUnitaryUpperBlock n p)
    (fun a b h => specialUnitaryUpperBlock_slMatrixUnit p h) f hd hc' y hy
  have h2 := hf.mem_isoSum_of_alternating (upperIndexBlock n p)ᶜ (specialUnitaryLowerBlock n p)
    (fun a b h => specialUnitaryLowerBlock_slMatrixUnit p h) f hdbar hcbar' y
    (fun m h => hy m ((sameBlock_compl _ _ _).mp h))
  refine hf.eq_zero_of_mem_isoSum_compl ?_ h1 h2
  have e : ({m | (y m).1 ∈ (upperIndexBlock n p)ᶜ ∧ (y m).2 ∉ (upperIndexBlock n p)ᶜ} :
      Finset (Fin i)) =
      ({m | ¬ ((y m).1 ∈ upperIndexBlock n p ∧ (y m).2 ∉ upperIndexBlock n p)} :
        Finset (Fin i)) := by
    refine filter_congr fun m _ => ?_
    have hm := hy m
    simp only [SameBlock] at hm
    simp only [mem_compl, not_not]
    tauto
  rw [e, card_filter_add_card_filter_not, card_univ, Fintype.card_fin,
    card_upperIndexBlock p hp, card_compl_upperIndexBlock p hp]
  exact hi

end Concentration

/-- **Reduction to Weyl's unitary trick.** `SpecialLinearUnitaryTrickStatement` implies
`SpecialUnitaryRegularHarmonicStatement`: the invariant inner product it provides makes
`eq_zero_of_specialUnitaryHarmonic` applicable. -/
theorem specialUnitaryRegularHarmonic_of_unitaryTrick
    (htrick : SpecialLinearUnitaryTrickStatement) : SpecialUnitaryRegularHarmonicStatement := by
  intro n p hp F _ _ _ σ hirr hreg i hi f hk hd hdbar hc hcbar
  obtain ⟨h, hσ⟩ := htrick n σ hirr
  let : InnerProductSpace.Core ℂ F := h
  let : NormedAddCommGroup F := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let : InnerProductSpace ℂ F := InnerProductSpace.ofCore h.toCore
  exact eq_zero_of_specialUnitaryHarmonic hp σ hirr hreg hσ hi f hk hd hdbar hc hcbar

end Langlands.Archimedean
