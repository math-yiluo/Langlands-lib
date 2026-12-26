import Langlands.Endoscopy.Generic.EvenDirections
import Langlands.Endoscopy.Generic.EvenDatumProof
import Langlands.Endoscopy.Generic.EvenShiftProof
import Langlands.Endoscopy.Tempered.ExponentialSupportProof
import Langlands.Endoscopy.Tempered.SplitPinnedProof

/-! # Scaling the Whittaker argument by the principal torus -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Filter NormedSpace HarmonicAnalysis EvenOrthogonal EvenOrthogonal.MatrixModel EvenShift Tempered
open scoped _root_.Topology _root_.Matrix

namespace EvenDirections
variable {m : ℕ}

section Torus
variable {F : Type} [Field F]

private def weights (m : ℕ) (F : Type) [Field F] : Fˣ →* (Index m → Fˣ) where
  toFun t i := t ^ (2 * level i) / t ^ (2 * m)
  map_one' := by funext i; simp
  map_mul' t s := by
    funext i
    simp only [Pi.mul_apply, mul_pow, div_mul_div_comm]

private def diag (m : ℕ) (F : Type) [Field F] :
    (Index m → Fˣ) →* (Matrix (Index m) (Index m) F)ˣ where
  toFun w := ⟨Matrix.diagonal fun i => (w i : F), Matrix.diagonal fun i => ((w i)⁻¹ : Fˣ),
    by simp [Matrix.diagonal_mul_diagonal], by simp [Matrix.diagonal_mul_diagonal]⟩
  map_one' := by apply Units.ext; simp
  map_mul' u v := by apply Units.ext; simp [Matrix.diagonal_mul_diagonal]

private theorem paired (t : Fˣ) (i : Index m) :
    (weights m F t i : F) * (weights m F t (mirror i) : F) = 1 := by
  rw [← Units.val_mul, ← Units.val_one (α := F)]
  congr 1
  change t ^ (2 * level i) / t ^ (2 * m) * (t ^ (2 * level (mirror i)) / t ^ (2 * m)) = 1
  rw [div_mul_div_comm, ← pow_add, ← pow_add, div_eq_one]
  congr 1
  have := level_mirror i
  omega

private theorem torus (m : ℕ) (d : Fˣ) :
    ∃ a : Fˣ →* evenPoints m d, ∀ (t : Fˣ) (X : Matrix (Index m) (Index m) F) i j,
      ((a t).val.val * X * ((a t)⁻¹).val.val) i j =
        ((t ^ (2 * level i) / t ^ (2 * level j) : Fˣ) : F) * X i j := by
  let A := (diag m F).comp (weights m F)
  have hd (t : Fˣ) : (A t).val = Matrix.diagonal (fun i => (weights m F t i : F)) := rfl
  have hA (t : Fˣ) : A t ∈ evenPoints m d := by
    constructor
    · rw [hd, Matrix.diagonal_transpose]
      ext i j
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, gram_row]
      by_cases h : j = mirror i
      · subst j
        rw [ite_eq_left rfl, mul_right_comm, paired, one_mul]
      · simp [h]
    · rw [hd, Matrix.det_diagonal, Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
      apply Finset.prod_eq_one
      rintro (_ | i) _
      · change ((t ^ (2*m) / t ^ (2*m) : Fˣ) : F) * ((t ^ (2*m) / t ^ (2*m) : Fˣ) : F) = 1
        simp
      · exact paired t (Sum.inl (some i))
  refine ⟨A.codRestrict _ hA, ?_⟩
  intro t X i j
  have hw : weights m F t i * weights m F t⁻¹ j = t ^ (2 * level i) / t ^ (2 * level j) := by
    rw [map_inv, Pi.inv_apply, ← div_eq_mul_inv]
    exact div_div_div_cancel_right _ _ _
  change ((A t).val * X * ((A t)⁻¹).val) i j = _
  rw [← map_inv, hd, hd, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_right_comm,
    ← Units.val_mul, hw]
end Torus

section Coordinates
variable {F : Type} [NontriviallyNormedField F] [CharZero F] [CompleteSpace F]

private abbrev Mat (m : ℕ) (F : Type) := Matrix (Index m) (Index m) F

private def reord (m : ℕ) (F : Type) [Field F] : Mat m F ≃ₐ[F] Matrix (Coord m) (Coord m) F :=
  Matrix.reindexAlgEquiv F F (Comparison.coordEquiv m)

omit [CharZero F] [CompleteSpace F] in
private theorem at_coord (X : Mat m F) (i j : Index m) :
    reord m F X (coord m i) (coord m j) = X i j := by
  change Matrix.reindex (Comparison.coordEquiv m) (Comparison.coordEquiv m) X _ _ = _
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Comparison.coordEquiv_symm_coord,
    Comparison.coordEquiv_symm_coord]

private theorem reord_exp (X : Mat m F) : reord m F (exp X) = exp (reord m F X) := by
  let e := reord m F
  let E := e.toLinearEquiv.toContinuousLinearEquiv
  rw [exp_eq_tsum F, exp_eq_tsum F]
  change E (∑' n : ℕ, ((n.factorial : F)⁻¹) • X ^ n) = _
  rw [E.map_tsum]
  apply tsum_congr
  intro n
  change e (((n.factorial : F)⁻¹) • X ^ n) = ((n.factorial : F)⁻¹) • e X ^ n
  rw [map_smul, map_pow]

omit [CharZero F] [CompleteSpace F] in
private theorem upper (X : Mat m F) (h : ∀ i j, level j ≤ level i → X i j = 0) :
    ∀ i j, j ≤ i → reord m F X i j = 0 := by
  intro i j
  obtain ⟨a,rfl⟩ := (Comparison.coordEquiv m).surjective i
  obtain ⟨b,rfl⟩ := (Comparison.coordEquiv m).surjective j
  change position m b ≤ position m a → reord m F X (coord m a) (coord m b) = 0
  rw [at_coord]
  intro hab
  apply h
  rcases a with (_|a)|(_|a) <;> rcases b with (_|b)|(_|b) <;>
    simp only [position, level] at hab ⊢ <;> omega

variable [IsUltrametricDist F]

private theorem adjacent (X : Mat m F) (h : ∀ i j, level j ≤ level i → X i j = 0)
    (i : Fin m) : exp X (left i) (next i) = X (left i) (next i) := by
  have hn : (coord m (next i)).val = i.val+1 := by
    change position m (next i) = i.val+1
    unfold next
    split <;> simp only [position]
    omega
  have he : coord m (left i) < coord m (next i) :=
    show i.val < (coord m (next i)).val by rw [hn]; omega
  have hu := upper X h
  rw [← at_coord (exp X), reord_exp,
    (exponentialSupport F _).1 _ ⟨_, SplitBC.Pinned.upper_nil hu⟩,
    SplitBC.Pinned.exp_entry hu _ _ hn.le, Matrix.one_apply_ne he.ne, zero_add, at_coord]

private theorem support (m : ℕ) : ∀ᶠ X : Mat m F in 𝓝 0,
    ∀ R : Index m → Index m → Prop, (∀ i j k, R i j → R j k → R i k) →
      ((∀ i j, ¬R i j → (exp X - 1) i j = 0) ↔ (∀ i j, ¬R i j → X i j = 0)) := by
  let e := Comparison.coordEquiv m
  have ht : Tendsto (reord m F) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (reord m F) := (reord m F).toLinearEquiv.continuous_of_finiteDimensional
    simpa only [map_zero] using hc.tendsto 0
  filter_upwards [ht.eventually (exponentialSupport F _).2.2] with X hX
  intro R hR
  have transfer (B : Mat m F) :
      (∀ i j, ¬ R (e.symm i) (e.symm j) → reord m F B i j = 0) ↔
        ∀ i j, ¬R i j → B i j = 0 := by
    constructor
    · intro h i j hij
      rw [← at_coord B i j]
      exact h (e i) (e j) (by simpa only [Equiv.symm_apply_apply] using hij)
    · intro h i j hij
      exact h _ _ hij
  rw [← transfer, ← transfer X, map_sub, map_one, reord_exp]
  exact hX.1 (fun i j => R (e.symm i) (e.symm j)) (fun _ _ _ => hR _ _ _)
end Coordinates
end EvenDirections

open EvenDirections in
theorem evenDirections : EvenDirectionsStatement := by
  intro F _ _ _ _ _ m d G U Q
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_ultrametric F
  let : ProperSpace F := .of_locallyCompactSpace F
  obtain ⟨a,ha⟩ := torus m d
  obtain ⟨_,_,_,hu,hq,hχ⟩ := evenDatum F m d
  refine ⟨a,ha,?_⟩
  filter_upwards [support (F := F) m] with X hX
  intro g hg t z
  have hz (i j) : z.val.val i j =
      ((t ^ (2 * level i) / t ^ (2 * level j) : Fˣ) : F) * exp X i j := by
    rw [← hg]
    exact ha t g.val.val i j
  have he (i j) : z.val.val i j = (1 : Matrix _ _ F) i j ↔ (exp X - 1) i j = 0 := by
    rw [Matrix.sub_apply, sub_eq_zero, hz]
    by_cases h : i = j
    · subst j
      rw [div_self', Units.val_one, one_mul]
    · rw [Matrix.one_apply_ne h, mul_eq_zero,
        or_iff_right (Units.ne_zero (t ^ (2 * level i) / t ^ (2 * level j)))]
  have hU : z ∈ U ↔ ∀ i j, level j ≤ level i → X i j = 0 := by
    have hh := hX (fun i j => level i < level j) (fun _ _ _ => lt_trans)
    simp only [not_lt] at hh
    rw [hu, ← hh]
    exact forall_congr' fun i => forall_congr' fun j => forall_congr' fun _ => he i j
  refine ⟨hU, ?_, ?_⟩
  · have hh := hX (fun i j => level j ≤ level i) (fun _ _ _ hij hjk => hjk.trans hij)
    simp only [not_le] at hh
    rw [hq, ← hh]
    refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun hij => ?_
    have hne : i ≠ j := fun e => hij.ne (congrArg _ e)
    rw [← he, Matrix.one_apply_ne hne]
  · intro ψ c u heq
    have hx := hU.mp (show z ∈ U by rw [heq]; exact u.property)
    have hs : (∑ i : Fin m, u.val.val.val (left i) (next i)) =
        (((t ^ 2)⁻¹ : Fˣ) : F) * ∑ i : Fin m, X (left i) (next i) := by
      rw [Finset.mul_sum, ← heq]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hpow : t ^ (2 * level (left i)) / t ^ (2 * level (next i)) = (t ^ 2)⁻¹ := by
        rw [level_next, mul_add, mul_one, pow_add, div_eq_iff_eq_mul]
        simp [left, level, mul_left_comm]
      rw [hz, hpow, adjacent X hx i]
    rw [(hχ ψ c).2 u, hs, mul_left_comm]

end Langlands.Endoscopy.Generic
