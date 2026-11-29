import Langlands.Covering.KazhdanPatterson.SeparatedBruhatProducts
import Langlands.Covering.KazhdanPatterson.SteinbergPushout

/-! # Exact cocycle values on mixed pairs of separated blocks -/

namespace Langlands.KazhdanPatterson

open Matrix (SpecialLinearGroup)
open GeneralLinear (determinant)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection_surjective)

attribute [local instance] trivialCoefficientAction

universe u v

variable {F A : Type u} [Field F] [CommGroup A]

/-- The bilinear symbol evaluated on the determinants in two possibly different ranks. -/
def crossDeterminantPairing (r t : ℕ) (H : Fˣ →* Fˣ →* A) :
    GeneralLinear r F →* GeneralLinear t F →* A :=
  ((MonoidHom.compHom' determinant).comp H).comp determinant

@[simp]
theorem crossDeterminantPairing_apply {r t : ℕ} (H : Fˣ →* Fˣ →* A)
    (g : GeneralLinear r F) (h : GeneralLinear t F) :
    crossDeterminantPairing r t H g h = H (determinant g) (determinant h) := rfl

private theorem symbol_prod_coords {s : ℕ} (H : Fˣ →* Fˣ →* A) (d d' : Fin s → Fˣ) :
    (∏ ij : Fin s × Fin s, H (d ij.1) (d' ij.2)) = H (∏ i, d i) (∏ j, d' j) := by
  rw [← Finset.univ_product_univ, Finset.prod_product]
  simp only [map_prod, MonoidHom.finsetProd_apply]
  rw [Finset.prod_comm]

variable {r t s : ℕ} (a b : ℕ) (ha : a + r ≤ s) (hb : b + t ≤ s) (hab : a + r ≤ b)

private theorem coordinateDiagonalParameters_prod {m n : ℕ} (I : Fin m ↪ Fin n) (d : Fin m → Fˣ) :
    (∏ i, coordinateDiagonalParameters I d i) = determinant (diagonalUnits d) := by
  change diagonalDeterminant (coordinateDiagonalParameters I d) = _
  rw [← determinant_diagonalUnits, ← glCoordinateEmbedding_diagonalUnits, glCoordinateEmbedding_determinant]

include hab in
/-- A diagonal mixed pair contributes one bilinear factor in the forward order. The
additional determinant twist contributes its own power in both orders. -/
theorem torusPairing_separatedIntervals (H : Fˣ →* Fˣ →* A) (c : ℤ) (d : Fin r → Fˣ) (d' : Fin t → Fˣ) :
    let T := coordinateDiagonalParameters (intervalCoordinateEmbedding a ha) d
    let T' := coordinateDiagonalParameters (intervalCoordinateEmbedding b hb) d'
    torusPairing H c T T' = crossDeterminantPairing r t H (diagonalUnits d) (diagonalUnits d') ^ (c + 1) ∧
    torusPairing H c T' T = crossDeterminantPairing t r H (diagonalUnits d') (diagonalUnits d) ^ c := by
  let I := intervalCoordinateEmbedding a ha
  let J := intervalCoordinateEmbedding b hb
  let T := coordinateDiagonalParameters I d
  let T' := coordinateDiagonalParameters J d'
  have hcoord {i j : Fin s} (hi : i ∈ Set.range I) (hj : j ∈ Set.range J) : i < j := by
    have hi' := (mem_range_intervalCoordinateEmbedding a ha i).mp hi
    have hj' := (mem_range_intervalCoordinateEmbedding b hb j).mp hj
    change i.val < j.val
    omega
  have hforward : (∏ ij ∈ (Finset.univ : Finset (Fin s × Fin s)).filter (fun ij => ij.1 < ij.2),
      H (T ij.1) (T' ij.2)) = H (∏ i, T i) (∏ i, T' i) := by
    rw [← symbol_prod_coords H T T']
    apply Finset.prod_filter_of_ne
    rintro ⟨i, j⟩ _ h
    have hi : i ∈ Set.range I := by
      by_contra hi
      exact h (by simp only [T, coordinateDiagonalParameters_outside I d hi, map_one, MonoidHom.one_apply])
    have hj : j ∈ Set.range J := by
      by_contra hj
      exact h (by simp only [T', coordinateDiagonalParameters_outside J d' hj, map_one])
    exact hcoord hi hj
  have hback : (∏ ij ∈ (Finset.univ : Finset (Fin s × Fin s)).filter (fun ij => ij.1 < ij.2),
      H (T' ij.1) (T ij.2)) = 1 := by
    apply Finset.prod_eq_one
    rintro ⟨i, j⟩ hij
    have hlt := (Finset.mem_filter.mp hij).2
    by_cases hj : j ∈ Set.range I
    · have hi : i ∉ Set.range J := fun hi => (not_lt_of_ge (hcoord hj hi).le) hlt
      simp only [T', coordinateDiagonalParameters_outside J d' hi, map_one, MonoidHom.one_apply]
    · simp only [T, coordinateDiagonalParameters_outside I d hj, map_one]
  constructor
  · change torusPairing H c T T' = _
    rw [torusPairing_apply, hforward, coordinateDiagonalParameters_prod I d, coordinateDiagonalParameters_prod J d']
    rw [crossDeterminantPairing_apply, zpow_add, zpow_one, mul_comm]
  · change torusPairing H c T' T = _
    rw [torusPairing_apply, hback, one_mul, coordinateDiagonalParameters_prod J d', coordinateDiagonalParameters_prod I d]
    rfl

/-- The mixed values of a normalized Bruhat cocycle follow from its torus formula. -/
theorem powerBruhatKPCocycle_separatedIntervals {r t : ℕ} {W : Type v} [Group W]
    {q : W →* SpecialLinearGroup (Fin (s + 1)) F}
    (a b : ℕ) (ha : a + (r + 1) ≤ s) (hb : b + (t + 1) ≤ s) (hab : a + (r + 1) ≤ b)
    (n : ℕ) (hq : Function.Surjective q) (hn : (n : F) ≠ 0)
    (hc : q.ker ≤ Subgroup.center W) (hk : ∀ z ∈ q.ker, z ^ n = 1)
    (ρ : q.ker →* A) (H : Fˣ →* Fˣ →* A) (c : ℤ)
    (hT : ∀ d d', powerBruhatKPCocycle n hq hn hc hk ρ H c (diagonalUnits d, diagonalUnits d') =
      torusPairing H c d d') (g : GeneralLinear (r + 1) F) (h : GeneralLinear (t + 1) F) :
    let σ := powerBruhatKPCocycle n hq hn hc hk ρ H c
    let I := glCoordinateEmbedding (intervalCoordinateEmbedding a ha)
    let J := glCoordinateEmbedding (intervalCoordinateEmbedding b hb)
    σ (I g, J h) = crossDeterminantPairing (r + 1) (t + 1) H g h ^ (c + 1) ∧
    σ (J h, I g) = crossDeterminantPairing (t + 1) (r + 1) H h g ^ c := by
  let S := (powerBruhatLiftData n hq hn hc hk).sectionMap
  let σ := powerBruhatKPCocycle n hq hn hc hk ρ H c
  let I := intervalCoordinateEmbedding a ha
  let J := intervalCoordinateEmbedding b hb
  let i := glCoordinateEmbedding (R := F) I
  let j := glCoordinateEmbedding (R := F) J
  obtain ⟨d, d', hd, hd', h₀, h₁⟩ := separatedBruhatFactorKernel n hn hq hc hk a ha b hb hab g h
  have hfirst : σ (i g, j h) = σ (i (diagonalUnits d), j (diagonalUnits d')) := by
    change ρ (S.factorKernel (determinantCoordinateMap I g) (determinantCoordinateMap J h)) *
        H (determinant (i g)) (determinant (j h)) ^ (c + 1) =
      ρ (S.factorKernel (determinantCoordinateMap I (diagonalUnits d))
        (determinantCoordinateMap J (diagonalUnits d'))) * H (determinant (i (diagonalUnits d)))
        (determinant (j (diagonalUnits d'))) ^ (c + 1)
    rw [h₀]
    simp only [i, j, glCoordinateEmbedding_determinant, hd, hd']
    rfl
  have hsecond : σ (j h, i g) = σ (j (diagonalUnits d'), i (diagonalUnits d)) := by
    change ρ (S.factorKernel (determinantCoordinateMap J h) (determinantCoordinateMap I g)) *
        H (determinant (j h)) (determinant (i g)) ^ (c + 1) =
      ρ (S.factorKernel (determinantCoordinateMap J (diagonalUnits d'))
        (determinantCoordinateMap I (diagonalUnits d))) * H (determinant (j (diagonalUnits d')))
        (determinant (i (diagonalUnits d))) ^ (c + 1)
    rw [h₁]
    simp only [i, j, glCoordinateEmbedding_determinant, hd, hd']
    rfl
  have ⟨hF, hB⟩ := torusPairing_separatedIntervals a b ha hb hab H c d d'
  constructor
  · change σ (i g, j h) = _
    rw [hfirst, show i (diagonalUnits d) = _ from glCoordinateEmbedding_diagonalUnits I d,
      show j (diagonalUnits d') = _ from glCoordinateEmbedding_diagonalUnits J d',
      hT, hF]
    simp only [crossDeterminantPairing_apply, hd, hd']
  · change σ (j h, i g) = _
    rw [hsecond, show j (diagonalUnits d') = _ from glCoordinateEmbedding_diagonalUnits J d',
      show i (diagonalUnits d) = _ from glCoordinateEmbedding_diagonalUnits I d,
      hT, hB]
    simp only [crossDeterminantPairing_apply, hd, hd']

/-- The exact mixed values of the normalized KP cocycle on separated intervals. -/
theorem steinbergKPCocycle_separatedIntervals {r t : ℕ}
    (a b : ℕ) (ha : a + (r + 1) ≤ s) (hb : b + (t + 1) ≤ s) (hab : a + (r + 1) ≤ b)
    (hc : (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
    (ρ : (typeASteinbergProjection s F).ker →* A) (n : ℕ) (hn : (n : F) ≠ 0) (hA : ∀ a : A, a ^ n = 1)
    (H : Fˣ →* Fˣ →* A) (c : ℤ) (hs : ∀ i x y, ρ (typeASteinbergDefect (TypeARoot.simple i) x y) = H⁻¹ x y)
    (skew : ∀ x y, H⁻¹ x y * H⁻¹ y x = 1) (g : GeneralLinear (r + 1) F) (h : GeneralLinear (t + 1) F) :
    let σ := steinbergKPCocycle hc ρ n hn hA H c
    let I := glCoordinateEmbedding (intervalCoordinateEmbedding a ha)
    let J := glCoordinateEmbedding (intervalCoordinateEmbedding b hb)
    σ (I g, J h) = crossDeterminantPairing (r + 1) (t + 1) H g h ^ (c + 1) ∧
    σ (J h, I g) = crossDeterminantPairing (t + 1) (r + 1) H h g ^ c := by
  let C := steinbergPushoutCocycle hc ρ
  exact powerBruhatKPCocycle_separatedIntervals a b ha hb hab n (projection_surjective C) hn
    C.ker_projection_le_center (C.ker_projection_pow n hA) C.kernelCoefficient H c
    (steinbergKPCocycle_diagonal hc ρ n hn hA H c hs skew) g h

end Langlands.KazhdanPatterson
