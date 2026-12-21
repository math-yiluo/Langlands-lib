import Langlands.Endoscopy.Classical.TitsObstruction
import Langlands.Endoscopy.Classical.EvenOrthogonalParabolicProof
import Langlands.Endoscopy.Classical.EvenOrthogonalSource

/-! # The interchange in split dimension four moves the extended Levi

The pinned interchange of the two hyperbolic pairs is realized by an explicit special
orthogonal matrix. It normalizes the diagonal torus, which is the connected Levi of the
line flag, and its square is `-1`. The split matrix of every element of the extended
Levi has a zero entry in the last row of the first column, whereas the conjugate of `ε` by
the interchange times any torus element has a nonzero entry there. -/

noncomputable section

namespace Langlands.Endoscopy.ClassicalTits.Four

open EvenOrthogonal (StandardFlag Index position full special standardTorus epsilon sourceMatrix)

universe u

theorem level_standard : level.Standard := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · decide
  · decide

theorem level_pos : level.pos = ∅ := by
  decide

theorem level_relative : level.Relative level interchange := by
  refine ⟨fun h => absurd h (by decide), fun x => ?_, by rw [level_pos]; rfl⟩
  ext i
  simp [Signed.act, level, Signed.identity]

theorem level_not_fullRelative : ¬level.FullRelative level interchange := by
  rintro ⟨_, _, h⟩
  have := h rfl 1 rfl
  simp [interchange] at this

/-- The split matrix of the pinned interchange in the coordinates `Index 1`. -/
def splitMatrix (F : Type u) [Field F] : Matrix (Index 1) (Index 1) F :=
  Matrix.of fun i j =>
    match i, j with
    | .inl (some _), .inl none => 1
    | .inl none, .inl (some _) => -1
    | .inr (some _), .inr none => 1
    | .inr none, .inr (some _) => -1
    | _, _ => 0

/-- The row of the nonzero entry in each column of the interchange matrix. -/
def partner : Index 1 → Index 1
  | .inl (some _) => .inl none
  | .inl none => .inl (some 0)
  | .inr none => .inr (some 0)
  | .inr (some _) => .inr none

theorem row_coord : ∀ i j : Index 1,
    row .even interchange (coord j) = coord i ↔ i = partner j := by
  decide

theorem coeff_coord (F : Type u) [Field F] :
    coeff .even F interchange (coord (.inl (some 0))) = -1 ∧
    coeff .even F interchange (coord (.inl none)) = 1 ∧
    coeff .even F interchange (coord (.inr none)) = 1 ∧
    coeff .even F interchange (coord (.inr (some 0))) = -1 := by
  have h0 : crossings interchange 0 = 1 := by decide
  have h1 : crossings interchange 1 = 0 := by decide
  have hf : ∀ i, interchange.flip i = false := fun _ => rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [coeff, dite_eq_left (show (coord (.inl (some 0))).val < 2 by decide)]
    show leading .even F interchange 0 = -1
    simp [leading, h0, hf]
  · rw [coeff, dite_eq_left (show (coord (.inl none)).val < 2 by decide)]
    show leading .even F interchange 1 = 1
    simp [leading, h1, hf]
  · rw [coeff, dite_eq_right (show ¬(coord (.inr none)).val < 2 by decide),
      dite_eq_left (show (coord (.inr none)).rev.val < 2 by decide)]
    show (if Kind.even = .symplectic ∧ interchange.flip 1 then -1 else 1) *
      (leading .even F interchange 1)⁻¹ = 1
    simp [leading, h1, hf]
  · rw [coeff, dite_eq_right (show ¬(coord (.inr (some 0))).val < 2 by decide),
      dite_eq_left (show (coord (.inr (some 0))).rev.val < 2 by decide)]
    show (if Kind.even = .symplectic ∧ interchange.flip 0 then -1 else 1) *
      (leading .even F interchange 0)⁻¹ = -1
    simp [leading, h0, hf]

theorem matrix_coord (F : Type u) [Field F] (i j : Index 1) :
    matrix .even F interchange (coord i) (coord j) = splitMatrix F i j := by
  obtain ⟨c0, c1, c2, c3⟩ := coeff_coord F
  change (if row .even interchange (coord j) = coord i then coeff .even F interchange (coord j)
    else 0) = _
  rw [if_congr (row_coord i j) rfl rfl]
  rcases i with (_|i)|(_|i) <;> rcases j with (_|j)|(_|j) <;>
    (try obtain rfl : i = 0 := Subsingleton.elim i 0) <;>
    (try obtain rfl : j = 0 := Subsingleton.elim j 0) <;>
    simp [partner, splitMatrix, c0, c1, c2, c3]

section Group

variable (F : Type u) [Field F]

open scoped _root_.Matrix

theorem splitMatrix_isometry : (splitMatrix F)ᵀ * GroupScheme.OrthogonalMatrix.polarMatrix (EvenOrthogonal.Half 1) F *
    splitMatrix F = GroupScheme.OrthogonalMatrix.polarMatrix (EvenOrthogonal.Half 1) F := by
  ext i j
  rcases i with (_|i)|(_|i) <;> rcases j with (_|j)|(_|j) <;>
    (try obtain rfl : i = 0 := Subsingleton.elim i 0) <;>
    (try obtain rfl : j = 0 := Subsingleton.elim j 0) <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_option, splitMatrix,
      GroupScheme.OrthogonalMatrix.polarMatrix, Matrix.one_apply]

theorem splitMatrix_mul_transpose : splitMatrix F * (splitMatrix F)ᵀ = 1 := by
  ext i j
  rcases i with (_|i)|(_|i) <;> rcases j with (_|j)|(_|j) <;>
    (try obtain rfl : i = 0 := Subsingleton.elim i 0) <;>
    (try obtain rfl : j = 0 := Subsingleton.elim j 0) <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_option, splitMatrix]

theorem transpose_mul_splitMatrix : (splitMatrix F)ᵀ * splitMatrix F = 1 := by
  ext i j
  rcases i with (_|i)|(_|i) <;> rcases j with (_|j)|(_|j) <;>
    (try obtain rfl : i = 0 := Subsingleton.elim i 0) <;>
    (try obtain rfl : j = 0 := Subsingleton.elim j 0) <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_option, splitMatrix]

theorem splitMatrix_sq : splitMatrix F * splitMatrix F = -1 := by
  ext i j
  rcases i with (_|i)|(_|i) <;> rcases j with (_|j)|(_|j) <;>
    (try obtain rfl : i = 0 := Subsingleton.elim i 0) <;>
    (try obtain rfl : j = 0 := Subsingleton.elim j 0) <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_option, splitMatrix]

theorem splitMatrix_det : (splitMatrix F).det = 1 := by
  have h21 : (splitMatrix F).toBlocks₂₁ = 0 := by
    ext i j
    rcases i with (_|i) <;> rcases j with (_|j) <;> simp [Matrix.toBlocks₂₁, splitMatrix]
  rw [← Matrix.fromBlocks_toBlocks (splitMatrix F), h21, Matrix.det_fromBlocks_zero₂₁,
    ← Matrix.det_reindex_self (finSuccEquiv 1).symm (splitMatrix F).toBlocks₁₁,
    ← Matrix.det_reindex_self (finSuccEquiv 1).symm (splitMatrix F).toBlocks₂₂,
    Matrix.det_fin_two, Matrix.det_fin_two]
  have e0 : (finSuccEquiv 1) 0 = none := rfl
  have e1 : (finSuccEquiv 1) 1 = some 0 := rfl
  simp [Matrix.reindex_apply, Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, splitMatrix, e0, e1]

end Group

section Points

variable (F : Type u) [Field F] [CharZero F]

open scoped _root_.Matrix

omit [CharZero F] in
private theorem root_sq : (1 : F) ^ 2 = algebraMap F F (1 : Fˣ).val := by simp

private theorem source_mul (g h : full 1 (1 : Fˣ)) :
    sourceMatrix (1 : F) (g * h) = sourceMatrix (1 : F) g * sourceMatrix (1 : F) h :=
  (EvenOrthogonal.sourceStatement F 1 (1 : Fˣ) F (1 : F) (root_sq F)).2.2.2.2.1 g h

private theorem source_injective :
    Function.Injective (sourceMatrix (m := 1) (d := (1 : Fˣ)) (1 : F)) :=
  (EvenOrthogonal.sourceStatement F 1 (1 : Fˣ) F (1 : F) (root_sq F)).2.2.2.1

private theorem source_epsilon :
    sourceMatrix (1 : F) (epsilon 1 (1 : Fˣ)) = EvenOrthogonal.middleSwap 1 F :=
  (EvenOrthogonal.sourceStatement F 1 (1 : Fˣ) F (1 : F) (root_sq F)).2.2.1

private theorem source_det (g : full 1 (1 : Fˣ)) :
    (sourceMatrix (1 : F) g).det = (EvenOrthogonal.det 1 (1 : Fˣ) g).val :=
  (EvenOrthogonal.sourceStatement F 1 (1 : Fˣ) F (1 : F) (root_sq F)).2.2.2.2.2.1 g

private theorem source_one : sourceMatrix (1 : F) (1 : full 1 (1 : Fˣ)) = 1 := by
  have hu : IsUnit (sourceMatrix (1 : F) (1 : full 1 (1 : Fˣ))) := by
    rw [Matrix.isUnit_iff_isUnit_det, source_det, map_one, Units.val_one]
    exact isUnit_one
  apply hu.mul_left_cancel
  rw [← source_mul, mul_one, Matrix.mul_one]

private theorem mem_torus (g : full 1 (1 : Fˣ)) :
    g ∈ standardTorus 1 (1 : Fˣ) ↔ ∀ i j, i ≠ j → sourceMatrix (1 : F) g i j = 0 :=
  (EvenOrthogonal.pairNormalizerStatement F 1 (1 : Fˣ)).2 F (1 : F) (root_sq F) g

private theorem torus_diagonal {g : full 1 (1 : Fˣ)} (hg : g ∈ standardTorus 1 (1 : Fˣ)) :
    ∃ d : Index 1 → F, sourceMatrix (1 : F) g = Matrix.diagonal d := by
  refine ⟨fun k => sourceMatrix (1 : F) g k k, ?_⟩
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · rw [Matrix.diagonal_apply_ne _ hij]
    exact (mem_torus F g).mp hg i j hij

/-- The pinned interchange is realized by an element of the rational orthogonal group. -/
theorem exists_interchange : ∃ g : full 1 (1 : Fˣ), sourceMatrix (1 : F) g = splitMatrix F := by
  refine ((EvenOrthogonal.sourceStatement F 1 (1 : Fˣ) F (1 : F) (root_sq F)).2.2.2.2.2.2.2
    (splitMatrix F)).mpr ⟨splitMatrix_isometry F, fun σ => ⟨fun _ => ?_, fun h1 => ?_⟩⟩
  · ext i j
    simpa using σ.commutes (splitMatrix F i j)
  · rw [map_one] at h1
    norm_num at h1

private theorem source_inv {g : full 1 (1 : Fˣ)} (hg : sourceMatrix (1 : F) g = splitMatrix F) :
    sourceMatrix (1 : F) g⁻¹ = (splitMatrix F)ᵀ := by
  have h : splitMatrix F * sourceMatrix (1 : F) g⁻¹ = 1 := by
    rw [← hg, ← source_mul, mul_inv_cancel, source_one]
  calc sourceMatrix (1 : F) g⁻¹
      = ((splitMatrix F)ᵀ * splitMatrix F) * sourceMatrix (1 : F) g⁻¹ := by
        rw [transpose_mul_splitMatrix, Matrix.one_mul]
    _ = (splitMatrix F)ᵀ := by rw [Matrix.mul_assoc, h, Matrix.mul_one]

omit [CharZero F] in
theorem conj_diagonal (d : Index 1 → F) (i j : Index 1) (hij : i ≠ j) :
    (splitMatrix F * Matrix.diagonal d * (splitMatrix F)ᵀ) i j = 0 := by
  rcases i with (_|i)|(_|i) <;> rcases j with (_|j)|(_|j) <;>
    (try obtain rfl : i = 0 := Subsingleton.elim i 0) <;>
    (try obtain rfl : j = 0 := Subsingleton.elim j 0) <;>
    (try exact absurd rfl hij) <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_option, splitMatrix,
      Matrix.diagonal_apply]

omit [CharZero F] in
theorem conj_diagonal' (d : Index 1 → F) (i j : Index 1) (hij : i ≠ j) :
    ((splitMatrix F)ᵀ * Matrix.diagonal d * splitMatrix F) i j = 0 := by
  rcases i with (_|i)|(_|i) <;> rcases j with (_|j)|(_|j) <;>
    (try obtain rfl : i = 0 := Subsingleton.elim i 0) <;>
    (try obtain rfl : j = 0 := Subsingleton.elim j 0) <;>
    (try exact absurd rfl hij) <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_option, splitMatrix,
      Matrix.diagonal_apply]

omit [CharZero F] in
theorem conj_swap_entry (d d' : Index 1 → F) :
    (splitMatrix F * Matrix.diagonal d * EvenOrthogonal.middleSwap 1 F *
      (Matrix.diagonal d' * (splitMatrix F)ᵀ)) (.inr (some 0)) (.inl (some 0)) =
      d (.inr none) * d' (.inl none) := by
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_option, splitMatrix,
    Matrix.diagonal_apply, EvenOrthogonal.middleSwap, Equiv.swap_apply_def]

theorem flag_connectedM : (flag F).connectedM = standardTorus 1 (1 : Fˣ) := by
  refine le_antisymm ?_ (EvenOrthogonal.standardFlagStatement F 1 (1 : Fˣ) (flag F)).2.2.2.1
  intro g hg
  have hbot : ∀ V : Submodule F (EvenOrthogonal.Space 1 F), V = ⊥ →
      g ∈ (EvenOrthogonal.form 1 (1 : Fˣ)).siegelParabolic V := by
    rintro V rfl
    exact Submodule.map_bot _
  have hflag0 : EvenOrthogonal.flag 1 F 0 = ⊥ :=
    Submodule.span_eq_bot.mpr fun _ ⟨_, hi, _⟩ => absurd hi (Nat.not_lt_zero _)
  have hopp0 : EvenOrthogonal.oppositeFlag 1 F 0 = ⊥ :=
    Submodule.span_eq_bot.mpr fun _ ⟨_, hi, _⟩ => absurd hi (Nat.not_lt_zero _)
  have hone : (1 : ℕ) ∈ ((flag F).cuts.ends : Set ℕ) := by
    simp [flag, EvenOrthogonal.SplitFour.lineCut]
  simp only [StandardFlag.connectedM, StandardFlag.connectedP, Subgroup.mem_inf,
    Subgroup.mem_iInf] at hg
  obtain ⟨⟨hs, hP⟩, hQ⟩ := hg
  have h1 := hP _ (Set.mem_union_left _ (Set.mem_image_of_mem _ hone))
  have h1' := hQ _ (Set.mem_union_left _ (Set.mem_image_of_mem _ hone))
  simp only [standardTorus, EvenOrthogonal.standardBorel, Subgroup.mem_inf, Subgroup.mem_map,
    Subgroup.mem_iInf]
  refine ⟨⟨⟨g, hs⟩, ?_, rfl⟩, ?_⟩
  · simp only [EvenOrthogonal.borel, Subgroup.mem_iInf, Subgroup.mem_comap]
    intro k
    rcases k with ⟨_ | _ | k, hk⟩
    · exact hbot _ hflag0
    · exact h1
    · omega
  · intro k
    rcases k with ⟨_ | _ | k, hk⟩
    · exact hbot _ hopp0
    · exact h1'
    · omega

theorem flag_stable : (flag F).Stable :=
  ((EvenOrthogonal.parabolicComponentStatement F 1 (1 : Fˣ) (flag F)).2.1).mpr (Or.inl rfl)

theorem flag_levi : EvenOrthogonal.TwoComponents (flag F).levi (flag F).connectedM :=
  ((EvenOrthogonal.parabolicComponentStatement F 1 (1 : Fˣ) (flag F)).2.2.2.1
    (flag_stable F)).2.2.1

/-- Every element of the extended Levi has a diagonal split matrix or a diagonal matrix
times the exchange of the middle axes, so the last row of the first column vanishes. -/
theorem levi_entry {z : full 1 (1 : Fˣ)} (hz : z ∈ (flag F).levi) :
    sourceMatrix (1 : F) z (.inr (some 0)) (.inl (some 0)) = 0 := by
  rcases ((flag_levi F).2.2 z).mp hz with hz | ⟨h, hh, rfl⟩
  · rw [flag_connectedM] at hz
    exact (mem_torus F z).mp hz _ _ (by simp)
  · rw [flag_connectedM] at hh
    obtain ⟨d, hd⟩ := torus_diagonal F hh
    rw [source_mul, source_epsilon, hd]
    simp [Matrix.mul_apply, Matrix.diagonal_apply, EvenOrthogonal.middleSwap,
      Equiv.swap_apply_def]

/-- Conjugating `ε` by `g m` with `m` in the torus puts a nonzero entry in the last row of
the first column. -/
theorem conj_entry {g m : full 1 (1 : Fˣ)} (hg : sourceMatrix (1 : F) g = splitMatrix F)
    (hm : m ∈ standardTorus 1 (1 : Fˣ)) :
    sourceMatrix (1 : F) ((g * m) * epsilon 1 (1 : Fˣ) * (g * m)⁻¹)
      (.inr (some 0)) (.inl (some 0)) ≠ 0 := by
  obtain ⟨d, hd⟩ := torus_diagonal F hm
  obtain ⟨d', hd'⟩ := torus_diagonal F (inv_mem hm)
  have hdd : ∀ k, d k * d' k = 1 := by
    intro k
    have h : Matrix.diagonal d * Matrix.diagonal d' = 1 := by
      rw [← hd, ← hd', ← source_mul, mul_inv_cancel, source_one]
    simpa [Matrix.diagonal_mul_diagonal] using congrFun (congrFun h k) k
  rw [mul_inv_rev]
  simp only [source_mul]
  rw [source_epsilon, source_inv F hg, hg, hd, hd', conj_swap_entry]
  exact mul_ne_zero (left_ne_zero_of_mul_eq_one (hdd _)) (right_ne_zero_of_mul_eq_one (hdd _))

theorem interchange_normalizes {g : full 1 (1 : Fˣ)}
    (hg : sourceMatrix (1 : F) g = splitMatrix F) :
    g ∈ Subgroup.normalizer (standardTorus 1 (1 : Fˣ) : Set (full 1 (1 : Fˣ))) := by
  rw [Subgroup.mem_normalizer_iff]
  intro h
  constructor
  · intro hh
    obtain ⟨d, hd⟩ := torus_diagonal F hh
    rw [mem_torus]
    intro i j hij
    rw [source_mul, source_mul, source_inv F hg, hg, hd]
    exact conj_diagonal F d i j hij
  · intro hh
    obtain ⟨d, hd⟩ := torus_diagonal F hh
    have he : h = g⁻¹ * (g * h * g⁻¹) * g := by group
    rw [he, mem_torus]
    intro i j hij
    rw [source_mul, source_mul, source_inv F hg, hg, hd]
    exact conj_diagonal' F d i j hij

private theorem source_sq {g : full 1 (1 : Fˣ)} (hg : sourceMatrix (1 : F) g = splitMatrix F) :
    sourceMatrix (1 : F) (g ^ 2) = -1 := by
  rw [pow_two, source_mul, hg, splitMatrix_sq]

theorem interchange_special {g : full 1 (1 : Fˣ)}
    (hg : sourceMatrix (1 : F) g = splitMatrix F) : g ∈ special 1 (1 : Fˣ) := by
  rw [MonoidHom.mem_ker]
  apply Units.ext
  rw [← source_det, hg, splitMatrix_det, Units.val_one]

theorem fails : Fails F := by
  obtain ⟨g, hg⟩ := exists_interchange F
  dsimp only [Fails]
  refine ⟨flag_connectedM F, (flag_levi F).2.1, g, interchange_special F hg,
    fun i j => by rw [hg, matrix_coord], ?_, ?_, ?_, ?_, ?_⟩
  · rw [flag_connectedM]
    exact interchange_normalizes F hg
  · intro m hm hx
    rw [flag_connectedM] at hm
    exact conj_entry F hg hm (levi_entry F hx)
  · rw [flag_connectedM, mem_torus]
    intro i j hij
    rw [source_sq F hg, Matrix.neg_apply, Matrix.one_apply_ne hij, neg_zero]
  · intro h _
    apply source_injective F
    rw [source_mul, source_mul, source_sq F hg, neg_one_mul, mul_neg_one]
  · apply source_injective F
    rw [show g ^ 4 = g ^ 2 * g ^ 2 by group, source_mul, source_sq F hg, source_one]
    simp

end Points

/-- The pair interchange in split `O₄` is a connected-Levi Weyl class that does not
transport the extended Levi, although its pinned square is central in that Levi. -/
theorem obstruction : ObstructionStatement.{u} :=
  ⟨level_standard, level_relative, level_not_fullRelative, fun F _ _ => fails F⟩

end Langlands.Endoscopy.ClassicalTits.Four
