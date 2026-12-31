import Langlands.Endoscopy.GenericIntertwining.ComplexClassicalTemperedStatements
import Langlands.Endoscopy.GenericIntertwining.EvenLeviCharacter
import Langlands.Endoscopy.GenericIntertwining.EvenMonomial

/-! # Weyl necessity for complex even special orthogonal principal series -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ComplexClassical

open SplitBC SelfDualBlocks ClassicalForm Langlands.Weil.Archimedean
open scoped _root_.Matrix

variable (m : ℕ)

set_option quotPrecheck false
local notation "L" => (evenBorel m).pair.leviSubgroup
local notation "I" => Index .sp (m + 1)
local notation "E" => evenSO m true ℂ
local notation "M" => Mat .sp (m + 1) ℂ
local notation "U" => GeneralLinear (size .sp (m + 1)) ℂ

private def evenTorusLevi (t : Fin (m+1) → ℂˣ) : L := by
  refine ⟨⟨diagonal .sp t, diagonal_mem_evenSO m t⟩, ?_⟩
  apply ((evenBorel m).mem_levi_iff_of_scalar (evenBorel_scalar m) _).mpr
  intro x y hxy
  change Matrix.diagonal (fun i => (weight .sp i t : ℂ)) x y = 0
  exact Matrix.diagonal_apply_ne _ (fun he => hxy (congrArg _ he))

private theorem evenTorusLevi_entry (t : Fin (m+1) → ℂˣ) (i : Fin (m+1)) :
    evenLeviUnits m (evenTorusLevi m t) (row .sp i) = t i := by
  apply Units.ext
  change Matrix.diagonal (fun j => (weight .sp j t : ℂ)) (row .sp i) (row .sp i) = _
  rw [Matrix.diagonal_apply_eq, weight_row_eq]

private theorem weight_of_nonzero_entry (g : E) (t : Fin (m+1) → ℂˣ) (y : L)
    (hy : (y : E) = g * (evenTorusLevi m t : E) * g⁻¹)
    (i j : I) (hij : ((g : U) : M) i j ≠ 0) :
    evenLeviUnits m y i = weight .sp j t := by
  have he : ((y.val : U) : M) * ((g : U) : M) =
      ((g : U) : M) * Matrix.diagonal (fun k => (weight .sp k t : ℂ)) :=
    congrArg (fun a : E => ((a : U) : M)) (show (y : E) * g = g * (evenTorusLevi m t : E) by
      rw [hy, inv_mul_cancel_right])
  have hy' : ((y.val : U) : M) = Matrix.diagonal (fun k => (evenLeviUnits m y k : ℂ)) :=
    (evenLevi_diag m y y.property).diagonal_diag.symm
  rw [hy'] at he
  have h := congrArg (fun B : M => B i j) he
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm (((g : U) : M) i j)] at h
  exact Units.ext (mul_right_cancel₀ hij h)

private theorem entry_signedPerm (g : E) (σ : Equiv.Perm (Fin (m+1))) (ε : Fin (m+1) → Bool)
    (hn : ∀ i, ((g : U) : M) (signedPerm .sp σ ε i) i ≠ 0)
    (t : Fin (m+1) → ℂˣ) (y : L) (hy : (y : E) = g * (evenTorusLevi m t : E) * g⁻¹)
    (i : Fin (m+1)) :
    evenLeviUnits m y (row .sp (σ i)) = if ε i then (t i)⁻¹ else t i := by
  have h (j : I) := weight_of_nonzero_entry m g t y hy _ _ (hn j)
  cases hi : ε i
  · simpa only [signedPerm_apply, revExtend_row, signedMap, hi, Bool.false_eq_true, ↓reduceIte,
      weight_row_eq] using h (row .sp i)
  · simpa only [signedPerm_apply, revExtend_rev_row, signedMap, hi, ↓reduceIte,
      Fin.rev_rev, weight_rev_row] using h (row .sp i).rev

private theorem character_prod (χ : TorusCharacter (m+1)) (y : L) :
    evenLeviCharacter m χ y = (↑(∏ i, χ i (evenLeviUnits m y (row .sp i))) : ℂ) := rfl

private theorem related_of_conjugate (χ χ' : TorusCharacter (m+1)) (g : E)
    (hg : ∀ x : L, ∃ y : L, (y : E) = g * (x : E) * g⁻¹ ∧
      evenLeviCharacter m χ y = evenLeviCharacter m χ' x) : EvenWeylRelated χ χ' := by
  have hu (i j k : I) (hj : ((g : U) : M) i j ≠ 0) (hk : ((g : U) : M) i k ≠ 0) : j = k := by
    apply eq_of_weight_sp
    intro t
    obtain ⟨y,hy,_⟩ := hg (evenTorusLevi m t)
    exact (weight_of_nonzero_entry m g t y hy i j hj).symm.trans
      (weight_of_nonzero_entry m g t y hy i k hk)
  have hJ := (mem_isometries (evenGram m true ℂ) g.val).mp g.property.1
  rw [evenGram_eq] at hJ
  have hd : ((g : U) : M).det = 1 := congrArg Units.val (MonoidHom.mem_ker.mp g.property.2)
  obtain ⟨σ,ε,he,hn⟩ := even_signed_support m _ hJ hd hu
  refine ⟨σ,ε,he,fun i z => ?_⟩
  let t : Fin (m+1) → ℂˣ := fun j => if j = i then z else 1
  obtain ⟨y,hy,hc⟩ := hg (evenTorusLevi m t)
  rw [character_prod, character_prod] at hc
  have hp := Units.ext hc
  have ha := entry_signedPerm m g σ ε hn t y hy
  have hleft : (∏ j, χ' j (evenLeviUnits m (evenTorusLevi m t) (row .sp j))) = χ' i z := by
    rw [Finset.prod_eq_single i]
    · simp [evenTorusLevi_entry, t]
    · intro j _ hj
      simp [evenTorusLevi_entry, t, hj]
    · simp
  rw [hleft] at hp
  rw [← hp, Finset.prod_eq_single (σ i)]
  · rw [ha]
    cases ε i <;> simp [t]
  · intro k _ hk
    obtain ⟨j,rfl⟩ := σ.surjective k
    have hj : j ≠ i := fun h => hk (congrArg σ h)
    simp [ha, t, hj]
  · simp

/-- Equivalent unitary principal series of `SO(2m+2, ℂ)` have inducing characters in the
same even signed permutation orbit. -/
theorem evenPrincipalSeriesDisjoint : EvenPrincipalSeriesDisjointStatement m := by
  intro d d' hd hd' he
  obtain ⟨g,hg⟩ := evenLeviCharacter_conjugate m d d' hd hd' he
  exact related_of_conjugate m _ _ g hg

end Langlands.Endoscopy.GenericIntertwining.ComplexClassical
