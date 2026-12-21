import Langlands.Endoscopy.Classical.TitsEvenWing
import Langlands.Endoscopy.Classical.TitsEvenActionProof
import Langlands.Endoscopy.Classical.TitsEvenEpsilonProof
import Langlands.Endoscopy.Classical.TitsMatrixProof
import Langlands.Endoscopy.Classical.TitsPinningProof
import Langlands.Endoscopy.Classical.EvenOrthogonalLeviProof
import Langlands.Endoscopy.Classical.EvenOrthogonalStandardFlagProof

/-! # Wing charts in a fixed splitting of the even orthogonal group: proof -/

noncomputable section

namespace Langlands.Endoscopy.ClassicalTits.Even

open Tempered
open EvenOrthogonal (Cuts StandardFlag)
open EvenOrthogonal.MatrixModel (standardParabolic wingBasis wingBasis_apply wingMap_apply mid
  mid' mid_ne_mid' swapMatrix)
open scoped Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints

universe u v

namespace RootChange

section Coroots

variable {n : ℕ}

/-- Every positive coroot of type D is `±e_u ± e_v` for distinct axes `u` and `v`. -/
theorem positive_even_cases {x : Lattice n} (hx : x ∈ positive .even n) :
    ∃ (s : Bool) (u : Fin n) (t : Bool) (v : Fin n), u ≠ v ∧ x = sgnAxis s u + sgnAxis t v := by
  rw [positive_even, Finset.mem_union, diffs, sums, Finset.mem_image, Finset.mem_image] at hx
  rcases hx with ⟨⟨u, v⟩, huv, rfl⟩ | ⟨⟨u, v⟩, huv, rfl⟩
  · exact ⟨false, u, true, v, (mem_pairs.1 huv).ne, axis_sub_axis u v⟩
  · exact ⟨false, u, false, v, (mem_pairs.1 huv).ne, axis_add_axis u v⟩

theorem pairPos_swapLast {u v : Fin n} (huv : u ≠ v) {s t : Bool} (h : PairPos .even s u t v) :
    PairPos .even (s ^^ decide (u.val + 1 = n)) u (t ^^ decide (v.val + 1 = n)) v := by
  have hu := u.isLt
  have hv := v.isLt
  have huv' : u.val ≠ v.val := fun e => huv (Fin.ext e)
  simp only [PairPos, Fin.lt_def] at h ⊢
  by_cases hu' : u.val + 1 = n <;> by_cases hv' : v.val + 1 = n <;> cases s <;> cases t <;>
    simp_all <;> omega

/-- The last sign change permutes the positive coroots of type D. -/
theorem swapLast_act_mem {x : Lattice n} (hx : x ∈ positive .even n) :
    (swapLast n).act x ∈ positive .even n := by
  obtain ⟨s, u, t, v, huv, rfl⟩ := positive_even_cases hx
  have h := (mem_positive_pair .even huv s t).1 hx
  rw [map_add, act_sgnAxis, act_sgnAxis]
  exact (mem_positive_pair .even huv _ _).2 (pairPos_swapLast huv h)

/-- No coroot is both positive and negative. -/
theorem neg_not_mem {x : Lattice n} (hx : x ∈ positive .even n) : -x ∉ positive .even n := by
  obtain ⟨s, u, t, v, huv, rfl⟩ := positive_even_cases hx
  have h := (mem_positive_pair .even huv s t).1 hx
  rw [neg_add, neg_sgnAxis, neg_sgnAxis, mem_positive_pair .even huv]
  intro h'
  simp only [PairPos, Fin.lt_def] at h h'
  have huv' : u.val ≠ v.val := fun e => huv (Fin.ext e)
  cases s <;> cases t <;> simp_all <;> omega

theorem returning_swapLast_left (a : Signed n) : returning .even (swapLast n) a = ∅ :=
  Finset.filter_false_of_mem fun _ hx h => neg_not_mem (swapLast_act_mem hx) h.1

theorem returning_swapLast_right (a : Signed n) : returning .even a (swapLast n) = ∅ := by
  refine Finset.filter_false_of_mem fun x _ h => ?_
  have h1 := swapLast_act_mem h.1
  rw [map_neg] at h1
  exact neg_not_mem h1 (by rw [neg_neg]; exact h.2)

theorem torus_zero (k : Kind) (K : Type*) [Field K] (t : Kˣ) :
    torus k K (0 : Lattice n) t = 1 := by
  rw [torus, ← Matrix.diagonal_one]
  congr 1
  funext j
  simp [exponent]

end Coroots

section Matrices

variable {n : ℕ} (K : Type v) [Field K] [CharZero K]

theorem matrix_mul_swapLast (a : Signed n) :
    matrix .even K a * matrix .even K (swapLast n) = matrix .even K (a.comp (swapLast n)) := by
  rw [matrixProduct .even n K (swapLast n) a (fun h => by cases h) (fun h => by cases h), defect,
    returning_swapLast_left, Finset.sum_empty, torus_zero, Matrix.mul_one]

theorem swapLast_mul_matrix (a : Signed n) :
    matrix .even K (swapLast n) * matrix .even K a = matrix .even K ((swapLast n).comp a) := by
  rw [matrixProduct .even n K a (swapLast n) (fun h => by cases h) (fun h => by cases h), defect,
    returning_swapLast_right, Finset.sum_empty, torus_zero, Matrix.mul_one]

/-- Conjugation by the matrix of the last sign change is the diagram involution. -/
theorem swapLast_conj (a : Signed n) :
    matrix .even K (swapLast n) * matrix .even K a * matrix .even K (swapLast n) =
      matrix .even K ((swapLast n).comp (a.comp (swapLast n))) := by
  rw [mul_assoc, matrix_mul_swapLast, swapLast_mul_matrix]

theorem swapLast_mul_self :
    matrix .even K (swapLast n) * matrix .even K (swapLast n) = 1 := by
  rw [swapLast_mul_matrix, show (swapLast n).comp (swapLast n) = Signed.identity n by
    ext i <;> simp [Signed.comp, swapLast, Signed.identity], Pinning.matrix_id]

end Matrices

section Signed

variable {n : ℕ}

theorem identity_comp (a : Signed n) : (Signed.identity n).comp a = a := by
  ext i <;> simp [Signed.comp, Signed.identity]

theorem comp_identity (a : Signed n) : a.comp (Signed.identity n) = a := by
  ext i <;> simp [Signed.comp, Signed.identity]

theorem swapLast_comp_swapLast_comp (a : Signed n) :
    (swapLast n).comp ((swapLast n).comp a) = a := by
  ext i <;> simp [Signed.comp, swapLast]

end Signed

section Reading

variable {F : Type u} [Field F] [NeZero (2 : F)] {K : Type v} [Field K] [CharZero K]
  [Algebra F K] {m : ℕ} {d : Fˣ}

/-- Changing the sign of the root changes the sign of the second middle row of the wing
basis. -/
theorem wingBasis_neg (r : K) (hr : r ≠ 0) :
    (wingBasis m (-r) (neg_ne_zero.mpr hr)).val = epsilonMatrix m * (wingBasis m r hr).val := by
  ext i j
  rw [epsilonMatrix, Matrix.diagonal_mul, wingBasis_apply, wingBasis_apply, wingMap_apply,
    wingMap_apply]
  by_cases hi : i = mid m
  · simp [hi, mid_ne_mid']
  · split_ifs <;> simp_all [div_neg]

omit [NeZero (2 : F)] [CharZero K] in
theorem swapMatrix_val :
    (swapMatrix m : GeneralLinear (SplitBC.size .sp (m + 1)) K).val =
      matrix .even K (swapLast (m + 1)) := by
  rw [matrix_swapLast, componentMatrix_swapLast]

omit [NeZero (2 : F)] in
/-- The splitting of `-r` exchanges the two middle columns of the splitting of `r`. -/
theorem splitting_neg (r : K) (hr : r ^ 2 = algebraMap F K d) :
    splitting m d (-r) (by rw [neg_sq, hr]) = splitting m d r hr * swapMatrix m := by
  apply Units.ext
  rw [Units.val_mul]
  unfold splitting
  rw [wingBasis_neg _ (root_ne_zero hr), epsilonMatrix_mul_wingBasis]

theorem read_neg (r : K) (hr : r ^ 2 = algebraMap F K d) (g : fullPoints m d) :
    (fullFrame m d (-r) (by rw [neg_sq, hr])).read g =
      matrix .even K (swapLast (m + 1)) * (fullFrame m d r hr).read g *
        matrix .even K (swapLast (m + 1)) := by
  have hs : (swapMatrix m : GeneralLinear _ K)⁻¹ = swapMatrix m := by
    rw [inv_eq_iff_mul_eq_one]
    apply Units.ext
    rw [Units.val_mul, swapMatrix_val, Units.val_one]
    exact swapLast_mul_self K
  have key : ∀ A B C D : Matrix (Fin (SplitBC.size .sp (m + 1))) (Fin (SplitBC.size .sp (m + 1))) K,
      A * B * C * (D * A) = A * (B * C * D) * A := by
    intro A B C D
    simp only [mul_assoc]
  simp only [fullFrame]
  rw [splitting_neg r hr, mul_inv_rev, hs, Units.val_mul, Units.val_mul, ← swapMatrix_val]
  exact key _ _ _ _

/-- The equality criterion of the first clause of `WingStatement`. -/
theorem read_iff (r : K) (hr : r ^ 2 = algebraMap F K d) (a : Signed (m + 1))
    (g : fullPoints m d) :
    (fullFrame m d r hr).read g = matrix .even K a ↔
      (fullFrame m d (-r) (by rw [neg_sq, hr])).read g =
        matrix .even K ((swapLast (m + 1)).comp (a.comp (swapLast (m + 1)))) := by
  rw [read_neg r hr, ← swapLast_conj]
  have hP := swapLast_mul_self K (n := m + 1)
  have hc : ∀ X : Matrix (Coord .even (m + 1)) (Coord .even (m + 1)) K,
      matrix .even K (swapLast (m + 1)) *
        (matrix .even K (swapLast (m + 1)) * X * matrix .even K (swapLast (m + 1))) *
          matrix .even K (swapLast (m + 1)) = X := by
    intro X
    simp only [← mul_assoc, hP, one_mul]
    rw [mul_assoc, hP, mul_one]
  constructor
  · intro h
    rw [h]
  · intro h
    rw [← hc ((fullFrame m d r hr).read g), h, hc]

theorem fullFrame_congr {r₁ r₂ : K} (h : r₁ = r₂) (h₁ : r₁ ^ 2 = algebraMap F K d)
    (h₂ : r₂ ^ 2 = algebraMap F K d) : fullFrame m d r₁ h₁ = fullFrame m d r₂ h₂ := by
  subst h
  rfl

theorem read_injective (r : K) (hr : r ^ 2 = algebraMap F K d) :
    Function.Injective (fullFrame m d r hr).read := by
  intro g g' h
  simp only [fullFrame] at h
  set S := splitting m d r hr
  have key : ∀ A : Matrix (Fin (SplitBC.size .sp (m + 1))) (Fin (SplitBC.size .sp (m + 1))) K,
      A = S.val * ((S⁻¹ : GeneralLinear _ K).val * A * S.val) * (S⁻¹ : GeneralLinear _ K).val := by
    intro A
    simp only [← mul_assoc, Units.mul_inv, one_mul]
    rw [mul_assoc, Units.mul_inv, mul_one]
  have hm : g.val.val.map (algebraMap F K) = g'.val.val.map (algebraMap F K) := by
    rw [key (g.val.val.map _), h, ← key]
  exact Subtype.ext (Units.ext (Matrix.map_injective (algebraMap F K).injective hm))

omit [NeZero (2 : F)] [CharZero K] in
theorem turned_iff {c : Cuts m} {w : {w : F // w ^ 2 = d.val}} {r : K} :
    Turned (⟨c, some w⟩ : StandardFlag m d) r ↔ algebraMap F K w.val = -r := by
  simp [Turned]

omit [NeZero (2 : F)] in
theorem turn_of_eq {c : Cuts m} {w : {w : F // w ^ 2 = d.val}} {r : K} (hr : r ≠ 0)
    (hw : algebraMap F K w.val = r) :
    turn (⟨c, some w⟩ : StandardFlag m d) r = Signed.identity (m + 1) := by
  rw [turn, ite_eq_right]
  rw [turned_iff, hw]
  intro h
  exact hr (CharZero.eq_neg_self_iff.mp h)

omit [NeZero (2 : F)] [CharZero K] in
theorem turn_of_eq_neg {c : Cuts m} {w : {w : F // w ^ 2 = d.val}} {r : K}
    (hw : algebraMap F K w.val = -r) :
    turn (⟨c, some w⟩ : StandardFlag m d) r = swapLast (m + 1) := by
  rw [turn, ite_eq_left (turned_iff.mpr hw)]

end Reading

section Levi

attribute [local instance] SplitBC.padic_charZero

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {m : ℕ} {d : F.Carrierˣ}

/-- The second clause of `WingStatement`: at last cut `m` the wing does not change the Levi. -/
theorem eraseWing_levi (s : StandardFlag m d) (h : s.cuts.last = m) :
    (standardParabolic F s).M = (standardParabolic F s.eraseWing).M ∧
      fullM s = fullM s.eraseWing := by
  refine ⟨?_, ?_⟩
  · rw [EvenOrthogonal.MatrixModel.standardParabolic_M F s,
      EvenOrthogonal.MatrixModel.standardParabolic_M F s.eraseWing,
      ((EvenOrthogonal.standardFlagStatement F.Carrier m d s).2.2.2.2.2.2.2 h).2]
  · have hs : stableFlag s = stableFlag s.eraseWing := by
      simp [stableFlag, h, EvenOrthogonal.StandardFlag.eraseWing]
    simp only [fullM, hs]

end Levi

end RootChange

open RootChange

/-- Wing charts describe the pinned action in one fixed splitting. -/
theorem wingStatement : WingStatement.{u, v} := by
  intro p _ F m d K _ _ _ r hr
  refine ⟨fun a g => read_iff r hr a g, fun s h => eraseWing_levi F s h, ?_⟩
  intro c c' w w' es hes et het B a ha g hg
  have hr0 : r ≠ 0 := root_ne_zero hr
  obtain ⟨r₀, hw⟩ : ∃ r₀ : K, algebraMap F.Carrier K w.val = r₀ := ⟨_, rfl⟩
  have hr₀ : r₀ ^ 2 = algebraMap F.Carrier K d := by rw [← hw, ← map_pow, w.property]
  -- The wing formula of `ActionStatement` in the splitting of `r₀`, followed by injectivity.
  have conclude : ∀ (o : ZMod 2) (a' : Signed (m + 1)),
      w'.val = (if o = 0 then w.val else -w.val) → Corresponds B 0 a' →
      (fullFrame m d r₀ hr₀).read g =
        matrix .even K (if o = 0 then a' else (swapLast (m + 1)).comp a') →
      WingConjugates F es et B g.val := by
    intro o a' hw' ha' hread
    obtain ⟨g', hg', -, hc⟩ :=
      (actionStatement F m d K r₀ hr₀).2.1 c c' w w' o hw hw' es hes et het B a' ha'
    rwa [read_injective r₀ hr₀ (hread.trans hg'.symm)]
  have hww : w'.val = w.val ∨ w'.val = -w.val :=
    sq_eq_sq_iff_eq_or_eq_neg.1 (w'.property.trans w.property.symm)
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hr₀.trans hr.symm) with h0 | h0
  · -- The source wing maps to `r`.
    have hw1 : algebraMap F.Carrier K w.val = r := hw.trans h0
    have hread : (fullFrame m d r₀ hr₀).read g = matrix .even K a := by
      rw [fullFrame_congr h0 hr₀ hr]
      exact hg
    rw [turn_of_eq hr0 hw1] at ha
    rcases hww with h | h
    · have hw'' : algebraMap F.Carrier K w'.val = r := by rw [h, hw1]
      rw [turn_of_eq hr0 hw'', identity_comp, comp_identity] at ha
      refine conclude 0 a (by rw [ite_eq_left rfl, h]) ha ?_
      rw [ite_eq_left rfl]
      exact hread
    · have hw'' : algebraMap F.Carrier K w'.val = -r := by rw [h, map_neg, hw1]
      rw [turn_of_eq_neg hw'', comp_identity] at ha
      refine conclude 1 _ (by rw [ite_eq_right (by decide), h]) ha ?_
      rw [ite_eq_right (by decide), swapLast_comp_swapLast_comp]
      exact hread
  · -- The source wing maps to `-r`.
    have hw1 : algebraMap F.Carrier K w.val = -r := hw.trans h0
    have hread : (fullFrame m d r₀ hr₀).read g =
        matrix .even K ((swapLast (m + 1)).comp (a.comp (swapLast (m + 1)))) := by
      rw [fullFrame_congr h0 hr₀ (by rw [neg_sq, hr])]
      exact (read_iff r hr a g).mp hg
    rw [turn_of_eq_neg hw1] at ha
    rcases hww with h | h
    · have hw'' : algebraMap F.Carrier K w'.val = -r := by rw [h, hw1]
      rw [turn_of_eq_neg hw''] at ha
      refine conclude 0 _ (by rw [ite_eq_left rfl, h]) ha ?_
      rw [ite_eq_left rfl]
      exact hread
    · have hw'' : algebraMap F.Carrier K w'.val = r := by rw [h, map_neg, hw1, neg_neg]
      rw [turn_of_eq hr0 hw'', identity_comp] at ha
      refine conclude 1 _ (by rw [ite_eq_right (by decide), h]) ha ?_
      rw [ite_eq_right (by decide)]
      exact hread

end Langlands.Endoscopy.ClassicalTits.Even
