import Langlands.Endoscopy.Real.ProductRealParametrize
import Langlands.Endoscopy.Real.ProductRealRegularOrbit

/-! # The action of type D root reflections on signed placements -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan
open RealReductive RealReductive.RealReductiveGroup

universe u v
variable {s : Shape} {k : s.I → ℕ}

/-- Exchange two target coordinates and optionally reverse both signs. -/
def exchange (i j : Index s) (b : Bool) (v : Move s) : Move s :=
  let u : Move s := (v.1.trans (Equiv.swap i j),v.2)
  if b then toggle (v.1.symm i) (toggle (v.1.symm j) u) else u

theorem flips_exchange (i j : Index s) (b : Bool) (v : Move s) :
    flips (exchange i j b v) = flips v := by
  cases b <;> simp only [exchange, Bool.false_eq_true, ↓reduceIte, flips_toggle, neg_neg] <;> rfl

theorem Chamber.exponent_exchange (C : Chamber s k) {i j : Index s} (hij : i ≠ j)
    (b : Bool) (v : Move s) (l : Index s) :
    C.exponent (exchange i j b v) (Equiv.swap i j l) =
      if b = true ∧ (l = i ∨ l = j) then -C.exponent v l else C.exponent v l := by
  cases b
  · simp [exchange, exponent]
  · simp only [exchange, toggle, exponent, ↓reduceIte, Equiv.symm_trans_apply,
      Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq,
      true_and]
    by_cases hi : l = i
    · subst l
      cases v.2 (v.1.symm i) <;> simp [hij]
    by_cases hj : l = j
    · subst l
      cases v.2 (v.1.symm j) <;> simp [hij.symm]
    simp [hi,hj]

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {F : Frame R 𝔥 P s}

namespace Frame

theorem reflect_form (hF : F.StandardCoroots) (j : Index s) (a : Fin j.val) (b : Bool)
    (l : Index s) :
    let i := a.castLE j.isLt.le
    R.compactCartanReflectWeight (F.index ⟨j,.inr (a,b)⟩).val (F.form l) =
      if b = true ∧ (l = i ∨ l = j) then -F.form (Equiv.swap i j l)
      else F.form (Equiv.swap i j l) := by
  intro i
  have hij : i ≠ j := ne_of_lt (show i < j from a.isLt)
  rw [R.compactCartanReflectWeight_apply, hF]
  by_cases hi : l = i
  · subst l
    cases b <;> simp [F.plus, F.minus, corootValue, show a.castLE j.isLt.le = i from rfl,
      hij]
  by_cases hj : l = j
  · subst l
    cases b <;> simp [F.plus, F.minus, corootValue, show a.castLE j.isLt.le = i from rfl,
      hij.symm]
  cases b <;> simp [corootValue, show a.castLE j.isLt.le = i from rfl, hi, hj,
    Equiv.swap_apply_of_ne_of_ne hi hj]

theorem reflect_weightForm (hF : F.StandardCoroots) (C : Chamber s k) (j : Index s)
    (a : Fin j.val) (b : Bool) (v : Move s) :
    R.compactCartanReflectWeight (F.index ⟨j,.inr (a,b)⟩).val (F.weightForm (C.exponent v)) =
      F.weightForm (C.exponent (exchange (a.castLE j.isLt.le) j b v)) := by
  let i := a.castLE j.isLt.le
  have hij : i ≠ j := ne_of_lt (show i < j from a.isLt)
  unfold weightForm
  rw [map_sum]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.swap i j)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul,reflect_form hF,C.exponent_exchange hij]
  by_cases h : b = true ∧ (l = i ∨ l = j) <;> simp [show a.castLE j.isLt.le = i from rfl,h]

theorem reflect_neg (ht : R.IsCompactCartan 𝔥) (α ν : 𝔥 →ₗ[ℝ] ℂ) :
    R.compactCartanReflectWeight (-α) ν = R.compactCartanReflectWeight α ν := by
  have hd : R.rootPairing 𝔥 (-α) (-α) = R.rootPairing 𝔥 α α := by
    rw [R.rootPairing_neg ht.2]
    simp [rootPairing]
  rw [R.compactCartanReflectWeight_apply, R.compactCartanReflectWeight_apply,
    R.compactCartanCorootEvaluation_apply, R.compactCartanCorootEvaluation_apply,
    hd, R.rootPairing_neg ht.2, mul_neg, neg_smul, smul_neg, neg_neg]

/-- Every root reflection in even dimension preserves the parity class of a move. -/
theorem exists_move_reflect (ht : R.IsCompactCartan 𝔥) (hP : R.IsCartanPositiveSystem 𝔥 P)
    (hF : F.StandardCoroots) (hn : s.NO % 2 = 0) (C : Chamber s k) (v : Move s)
    {α : 𝔥 →ₗ[ℝ] ℂ} (hα : R.IsRoot 𝔥 α) :
    ∃ w : ParityMoves v, R.compactCartanReflectWeight α (F.weightForm (C.exponent v)) =
      F.weightForm (C.exponent w.val) := by
  have aux (β : 𝔥 →ₗ[ℝ] ℂ) (hb : β ∈ P) :
      ∃ w : ParityMoves v, R.compactCartanReflectWeight β (F.weightForm (C.exponent v)) =
        F.weightForm (C.exponent w.val) := by
    obtain ⟨⟨j,r⟩,hr⟩ := F.index.surjective ⟨β,hb⟩
    rw [← show (F.index ⟨j,r⟩).val = β from congrArg Subtype.val hr]
    rcases r with a | ⟨a,b⟩
    · have := a.isLt
      omega
    exact ⟨⟨_,(flips_exchange _ _ _ _).symm⟩,reflect_weightForm hF C j a b v⟩
  rcases (hP.1 α).mp hα with hp|hp
  · exact aux α hp
  · simpa only [reflect_neg ht] using aux (-α) hp

end Frame
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
