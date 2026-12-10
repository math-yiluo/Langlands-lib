import Langlands.Shimura.Unitary.UnitaryLastRowSphereBox
import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# Fibers of the last row map on the unitary group

The last row of a unitary matrix is unchanged by left multiplication by an
upper-left unitary block. These orbits are the full fibers of the last row map.
-/

open Matrix

namespace Langlands.Shimura

noncomputable section

set_option autoImplicit false

variable {m : ℕ}

local notation "U" k:max => Matrix.unitaryGroup (Fin k) ℂ
local notation "M" k:max => Matrix (Fin k) (Fin k) ℂ
local notation "Full" k:max => Matrix (Fin k ⊕ Fin 1) (Fin k ⊕ Fin 1) ℂ
local notation "e" k:max => (finSumFinEquiv : Fin k ⊕ Fin 1 ≃ Fin (k + 1))
local notation "reindexBlock" k:max => Matrix.reindexAlgEquiv ℝ ℂ (e k)

/-- Embed the smaller unitary group in the upper-left block with last diagonal
entry one. -/
def unitaryLastRowBlock (m : ℕ) : ContinuousMonoidHom (U m) (U (m + 1)) where
  toFun a := ⟨(reindexBlock m) (fromBlocks a.val 0 0 (1 : M 1)), by
    rw [Matrix.mem_unitaryGroup_iff]
    change (reindexBlock m) (fromBlocks a.val 0 0 (1 : M 1)) *
        (reindexBlock m) (star (fromBlocks a.val 0 0 (1 : M 1))) = 1
    rw [← map_mul, ← map_one (reindexBlock m), (reindexBlock m).injective.eq_iff]
    have ha := Matrix.mem_unitaryGroup_iff.mp a.prop
    rw [Matrix.star_eq_conjTranspose] at ha
    simp [Matrix.star_eq_conjTranspose, fromBlocks_conjTranspose, fromBlocks_multiply,
      ha, fromBlocks_one]⟩
  map_one' := Subtype.ext (by
    change (reindexBlock m) (fromBlocks (1 : M m) 0 0 (1 : M 1)) = 1
    rw [fromBlocks_one, map_one])
  map_mul' a b := Subtype.ext (by
    change (reindexBlock m) (fromBlocks (a.val * b.val) 0 0 (1 : M 1)) =
      (reindexBlock m) (fromBlocks a.val 0 0 (1 : M 1)) *
        (reindexBlock m) (fromBlocks b.val 0 0 (1 : M 1))
    rw [← map_mul]
    simp [fromBlocks_multiply])
  continuous_toFun := by
    refine (continuous_matrix fun i j => ?_).subtype_mk _
    change Continuous
      (fun a : U m => (fromBlocks a.val 0 0 (1 : M 1)) ((e m).symm i) ((e m).symm j))
    rcases (e m).symm i with i' | i' <;> rcases (e m).symm j with j' | j'
    · exact (continuous_apply j').comp ((continuous_apply i').comp continuous_subtype_val)
    all_goals exact continuous_const

theorem unitaryLastRowBlock_injective (m : ℕ) :
    Function.Injective (unitaryLastRowBlock m) := by
  intro a b h
  apply Subtype.ext
  exact (fromBlocks_inj.mp ((reindexBlock m).injective (congrArg Subtype.val h))).1

private theorem lastRowBlock_row (a : U m) (j : Fin (m + 1)) :
    (unitaryLastRowBlock m a).val (Fin.last m) j = (1 : M (m + 1)) (Fin.last m) j := by
  change (fromBlocks a.val 0 0 (1 : M 1)) ((e m).symm (Fin.last m)) ((e m).symm j) = _
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp
  · simp [(Fin.castSucc_ne_last i).symm]

private theorem mul_row_congr {ι : Type*} [Fintype ι] {i : ι}
    {a b : Matrix ι ι ℂ} (h : ∀ j, a i j = b i j) (c : Matrix ι ι ℂ) (j : ι) :
    (a * c) i j = (b * c) i j := by
  simp only [Matrix.mul_apply, h]

private theorem exists_lastRowBlock_of_row_one (g : U (m + 1))
    (h : ∀ j, g.val (Fin.last m) j = (1 : M (m + 1)) (Fin.last m) j) :
    ∃ a : U m, g = unitaryLastRowBlock m a := by
  let x : Full m := (reindexBlock m).symm g.val
  let j₀ : Fin m ⊕ Fin 1 := Sum.inr 0
  have hrow (j : Fin m ⊕ Fin 1) : x j₀ j = (1 : Full m) j₀ j := by
    change g.val (Fin.last m) ((e m) j) = (1 : Full m) j₀ j
    rw [h]
    exact congrArg (fun z : Full m => z j₀ j) (map_one (reindexBlock m).symm)
  have hunit : x * star x = 1 := by
    change (reindexBlock m).symm g.val * (reindexBlock m).symm (star g.val) = 1
    rw [← map_mul, Matrix.mem_unitaryGroup_iff.mp g.prop, map_one]
  have hcol (i : Fin m ⊕ Fin 1) : x i j₀ = (1 : Full m) i j₀ := by
    have hstar : (star x) j₀ i = (1 : Full m) j₀ i := by
      simpa only [one_mul, hunit] using (mul_row_congr hrow (star x) i).symm
    calc
      x i j₀ = star ((star x) j₀ i) := (star_star _).symm
      _ = star ((1 : Full m) j₀ i) := congrArg star hstar
      _ = (1 : Full m) i j₀ := by
        change (star (1 : Full m)) i j₀ = _
        rw [star_one]
  have h₁₂ : x.toBlocks₁₂ = 0 := by
    ext i j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    simpa [j₀, Matrix.toBlocks₁₂, Matrix.one_apply] using hcol (Sum.inl i)
  have h₂₁ : x.toBlocks₂₁ = 0 := by
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simpa [j₀, Matrix.toBlocks₂₁, Matrix.one_apply] using hrow (Sum.inl j)
  have h₂₂ : x.toBlocks₂₂ = 1 := by
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst i
    subst j
    simpa [j₀, Matrix.toBlocks₂₂, Matrix.one_apply] using hrow j₀
  have hx : fromBlocks x.toBlocks₁₁ 0 0 (1 : M 1) = x := by
    rw [← h₁₂, ← h₂₁, ← h₂₂, fromBlocks_toBlocks]
  have h₁₁ : x.toBlocks₁₁ * star x.toBlocks₁₁ = 1 := by
    rw [← hx, Matrix.star_eq_conjTranspose, fromBlocks_conjTranspose,
      fromBlocks_multiply, ← fromBlocks_one (l := Fin m) (m := Fin 1)] at hunit
    simpa [Matrix.star_eq_conjTranspose] using (fromBlocks_inj.mp hunit).1
  refine ⟨⟨x.toBlocks₁₁, Matrix.mem_unitaryGroup_iff.mpr h₁₁⟩, Subtype.ext ?_⟩
  change g.val = (reindexBlock m) (fromBlocks x.toBlocks₁₁ 0 0 (1 : M 1))
  rw [hx, AlgEquiv.apply_symm_apply]

private theorem lastRowSphere_eq_iff_entries (g k : U (m + 1)) :
    unitaryLastRowSphere g = unitaryLastRowSphere k ↔
      ∀ j, g.val (Fin.last m) j = k.val (Fin.last m) j := by
  rw [Subtype.ext_iff, unitaryLastRowSphere_val, unitaryLastRowSphere_val]
  constructor
  · intro h j
    exact congrArg (fun v : EuclideanSpace ℂ (Fin (m + 1)) => v j) h
  · intro h
    ext j
    exact h j

/-- Left multiplication by the upper-left unitary block preserves the last row. -/
theorem unitaryLastRowSphere_block_mul (a : U m) (g : U (m + 1)) :
    unitaryLastRowSphere (unitaryLastRowBlock m a * g) = unitaryLastRowSphere g := by
  apply (lastRowSphere_eq_iff_entries _ _).mpr
  intro j
  change ((unitaryLastRowBlock m a).val * g.val) (Fin.last m) j = _
  simpa only [one_mul] using mul_row_congr (lastRowBlock_row a) g.val j

/-- Equal last rows characterize orbits under left multiplication by the
upper-left unitary block. -/
theorem unitaryLastRowSphere_eq_iff (g k : U (m + 1)) :
    unitaryLastRowSphere g = unitaryLastRowSphere k ↔
      ∃ a : U m, g = unitaryLastRowBlock m a * k := by
  constructor
  · intro h
    have hk : ∀ j, (g * k⁻¹).val (Fin.last m) j = (1 : M (m + 1)) (Fin.last m) j := by
      intro j
      have hj := mul_row_congr ((lastRowSphere_eq_iff_entries g k).mp h) (k⁻¹).val j
      change (g * k⁻¹).val (Fin.last m) j = (k * k⁻¹).val (Fin.last m) j at hj
      rw [mul_inv_cancel] at hj
      exact hj
    obtain ⟨a, ha⟩ := exists_lastRowBlock_of_row_one (g * k⁻¹) hk
    exact ⟨a, by simpa [mul_assoc] using congrArg (· * k) ha⟩
  · rintro ⟨a, rfl⟩
    exact unitaryLastRowSphere_block_mul a k

end

end Langlands.Shimura
