import Langlands.Covering.KazhdanPatterson.PaddedDeterminantMap
import Langlands.Covering.KazhdanPatterson.SeparatedCocycleValues

/-! # Cocycle factors and exponents for the padded determinant embedding -/

namespace Langlands.KazhdanPatterson

open Matrix (SpecialLinearGroup)
open GeneralLinear (determinant)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl inl_injective projection_surjective sectionMap sectionMap_mul)

attribute [local instance] trivialCoefficientAction

universe u

private theorem cocycle_mul_pairs {G A : Type*} [Group G] [CommGroup A] (σ : CentralTwoCocycle G A)
    {a b c d : G} (hab : Commute a b) (hcd : Commute c d) (had : Commute a d)
    (hba : σ (b, a) = 1) (hdc : σ (d, c) = 1) (hda : σ (d, a) = 1) (hbc : σ (b * d, a * c) = 1) :
    σ (a * b, c * d) = σ (a, c) * σ (b, d) * σ (a, d) := by
  let S := sectionMap σ
  let i := inl σ
  have hrev {x y : G} (hxy : Commute x y) (hyx : σ (y, x) = 1) : S (x * y) = S y * S x := by
    rw [sectionMap_mul, hyx, map_one, one_mul, hxy.eq]
  have had' : S a * S d = i (σ (a, d)) * (S d * S a) :=
    (sectionMap_mul σ a d).trans (congrArg (i (σ (a, d)) * ·) (hrev had hda))
  have habcd : (a * b) * (c * d) = (b * d) * (a * c) := by
    calc
      _ = b * (a * (c * d)) := by rw [hab.eq, mul_assoc]
      _ = b * ((a * d) * c) := by rw [hcd.eq, mul_assoc a]
      _ = _ := by rw [had.eq]; simp only [mul_assoc]
  have hbcomm : S b * i (σ (a, d)) = i (σ (a, d)) * S b :=
    Subgroup.mem_center_iff.mp (σ.inl_mem_center _) _
  have hbdcomm : S (b * d) * i (σ (a, c)) = i (σ (a, c)) * S (b * d) :=
    Subgroup.mem_center_iff.mp (σ.inl_mem_center _) _
  have h : S (a * b) * S (c * d) = i (σ (a, c) * σ (b, d) * σ (a, d)) * S ((a * b) * (c * d)) := by
    rw [hrev hab hba, hrev hcd hdc]
    calc
      _ = S b * (S a * S d) * S c := by simp only [mul_assoc]
      _ = (S b * i (σ (a, d))) * ((S d * S a) * S c) := by rw [had']; simp only [mul_assoc]
      _ = i (σ (a, d)) * ((S b * S d) * (S a * S c)) := by rw [hbcomm]; simp only [mul_assoc]
      _ = i (σ (a, d)) * ((i (σ (b, d)) * S (b * d)) * (i (σ (a, c)) * S (a * c))) := by
        rw [show S b * S d = _ from sectionMap_mul σ b d, show S a * S c = _ from sectionMap_mul σ a c]
      _ = i (σ (a, d)) * (i (σ (b, d)) * (S (b * d) * i (σ (a, c))) * S (a * c)) := by simp only [mul_assoc]
      _ = i (σ (a, d) * σ (b, d) * σ (a, c)) * (S (b * d) * S (a * c)) := by
        rw [hbdcomm, map_mul, map_mul]; simp only [mul_assoc]
      _ = _ := by
        rw [sectionMap_mul, hbc, map_one, one_mul, habcd]
        congr 2
        ac_rfl
  have hh := (sectionMap_mul σ (a * b) (c * d)).symm.trans h
  exact inl_injective σ (mul_right_cancel hh)

variable {F A : Type u} [Field F] [CommGroup A]

/-- The cocycle of the normalized Bruhat section, a section chosen inside the Steinberg pushout
by the recipe of Banks–Levy–Sepanski, before determinant pullback and twisting; `ρ` is an
arbitrary kernel homomorphism. Its determinant pullback `steinbergKPCocycle` is not the cocycle
printed by Kazhdan–Patterson, p. 39. When `ρ` takes the simple torus defects to `H⁻¹` and `H` is
skew, `steinbergKPCocycle_diagonal` gives the torus values `∏_{i<j} H(tᵢ,uⱼ) * H(det t, det u)^c`;
for `H` the Hilbert symbol and `c = 0` this is the printed torus formula, and for other `c` it is
that formula with the same determinant twist. The printed cocycle does not satisfy the block
formula (Banks–Levy–Sepanski, printed p. 132). -/
noncomputable def steinbergBruhatSLCocycle {s : ℕ}
    (hc : (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
    (ρ : (typeASteinbergProjection s F).ker →* A) (n : ℕ) (hn : (n : F) ≠ 0)
    (hA : ∀ a : A, a ^ n = 1) : CentralTwoCocycle (SpecialLinearGroup (Fin (s + 1)) F) A :=
  let C := steinbergPushoutCocycle hc ρ
  (powerBruhatLiftData n (projection_surjective C) hn C.ker_projection_le_center
    (C.ker_projection_pow n hA)).factorCocycle C.kernelCoefficient C.ker_projection_le_center

variable {s : ℕ}
  (hc : (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
  (ρ : (typeASteinbergProjection s F).ker →* A) (n : ℕ) (hn : (n : F) ≠ 0) (hA : ∀ a : A, a ^ n = 1)
  (H : Fˣ →* Fˣ →* A)

/-- The untwisted SL pullback differs from the normalized KP cocycle at exponent zero
by the inverse determinant symbol. -/
theorem steinbergBruhatSLCocycle_pullback (g h : GeneralLinear s F) :
    (steinbergBruhatSLCocycle hc ρ n hn hA).pullback determinantEmbedding (g, h) =
      steinbergKPCocycle hc ρ n hn hA H 0 (g, h) * H (determinant g) (determinant h) ^ (-1 : ℤ) := by
  change _ = ((steinbergBruhatSLCocycle hc ρ n hn hA) (determinantEmbedding g, determinantEmbedding h) *
      H (determinant g) (determinant h) ^ ((0 : ℤ) + 1)) * _
  simp only [CentralTwoCocycle.pullback_apply, zero_add, zpow_one, zpow_neg_one, mul_inv_cancel_right]

variable (hs : ∀ i x y, ρ (typeASteinbergDefect (TypeARoot.simple i) x y) = H⁻¹ x y)
  (skew : ∀ x y, H⁻¹ x y * H⁻¹ y x = 1)

private theorem gl_zero_eq_one (g : GeneralLinear 0 F) : g = 1 := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  exact i.elim0

include hs skew in
/-- The two mixed values of the block-compatible representative at twist zero, also allowing an
empty block. The cocycle printed by Kazhdan–Patterson does not satisfy this formula. -/
theorem steinbergKPCocycle_zero_mixed {r t : ℕ} (a b : ℕ) (ha : a + r ≤ s) (hb : b + t ≤ s) (hab : a + r ≤ b)
    (g : GeneralLinear r F) (h : GeneralLinear t F) :
    let σ := steinbergKPCocycle hc ρ n hn hA H 0
    let I := glCoordinateEmbedding (intervalCoordinateEmbedding a ha)
    let J := glCoordinateEmbedding (intervalCoordinateEmbedding b hb)
    σ (I g, J h) = H (determinant g) (determinant h) ∧ σ (J h, I g) = 1 := by
  cases r with
  | zero => simp only [gl_zero_eq_one g, map_one, NormalizedTwoCocycle.one_left, NormalizedTwoCocycle.one_right,
      MonoidHom.one_apply, and_self]
  | succ r =>
    cases t with
    | zero => simp only [gl_zero_eq_one h, map_one, NormalizedTwoCocycle.one_left, NormalizedTwoCocycle.one_right, and_self]
    | succ t => simpa only [crossDeterminantPairing_apply, zero_add, zpow_one, zpow_zero] using
        steinbergKPCocycle_separatedIntervals a b ha hb hab hc ρ n hn hA H 0 hs skew g h

include hs skew in
/-- The normalized cocycle on a product of two separated blocks at twist zero. -/
theorem steinbergKPCocycle_zero_blockProduct {r t : ℕ} (a b : ℕ) (ha : a + r ≤ s) (hb : b + t ≤ s) (hab : a + r ≤ b)
    (g g' : GeneralLinear r F) (h h' : GeneralLinear t F) :
    let σ := steinbergKPCocycle hc ρ n hn hA H 0
    let I := glCoordinateEmbedding (intervalCoordinateEmbedding a ha)
    let J := glCoordinateEmbedding (intervalCoordinateEmbedding b hb)
    σ (I g * J h, I g' * J h') = σ (I g, I g') * σ (J h, J h') * H (determinant g) (determinant h') := by
  let I := intervalCoordinateEmbedding a ha
  let J := intervalCoordinateEmbedding b hb
  let i := glCoordinateEmbedding (R := F) I
  let j := glCoordinateEmbedding (R := F) J
  let σ := steinbergKPCocycle hc ρ n hn hA H 0
  have hcomm (x : GeneralLinear r F) (y : GeneralLinear t F) : Commute (i x) (j y) :=
    glCoordinateEmbedding_commute I J (intervalCoordinateEmbedding_disjoint a b ha hb hab) x y
  have hmix := steinbergKPCocycle_zero_mixed hc ρ n hn hA H hs skew a b ha hb hab
  have ht : σ (j h * j h', i g * i g') = 1 := by
    rw [← map_mul i, ← map_mul j]
    exact (hmix (g * g') (h * h')).2
  change σ (i g * j h, i g' * j h') = _
  rw [cocycle_mul_pairs σ (hcomm g h) (hcomm g' h') (hcomm g h') (hmix g h).2 (hmix g' h').2 (hmix g h').2 ht,
    (hmix g h').1]

/-- Filling the complement of a diagonal pair with units equal to one leaves its untwisted
pairing unchanged when the coordinate order is preserved. -/
theorem torusPairing_coordinateDiagonal_zero {r t : ℕ} (f : Fin r ↪ Fin t) (hf : StrictMono f)
    (x y : Fin r → Fˣ) :
    torusPairing H 0 (coordinateDiagonalParameters f x) (coordinateDiagonalParameters f y) = torusPairing H 0 x y := by
  let S : Finset (Fin t × Fin t) := Finset.univ.filter (fun ij => ij.1 < ij.2)
  let T : Finset (Fin r × Fin r) := Finset.univ.filter (fun ij => ij.1 < ij.2)
  let j := f.prodMap f
  have hsub : T.map j ⊆ S := by
    intro p hp
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_map.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf (Finset.mem_filter.mp hij).2⟩
  let p (ij : Fin t × Fin t) := H (coordinateDiagonalParameters f x ij.1) (coordinateDiagonalParameters f y ij.2)
  simp only [torusPairing_apply, zpow_zero, mul_one]
  change (∏ ij ∈ S, p ij) = ∏ ij ∈ T, H (x ij.1) (y ij.2)
  calc
    _ = ∏ ij ∈ T.map j, p ij := by
      symm
      apply Finset.prod_subset hsub
      rintro ⟨i, j'⟩ hij hn
      by_cases hi : i ∈ Set.range f <;> by_cases hj : j' ∈ Set.range f
      · obtain ⟨i, rfl⟩ := hi
        obtain ⟨j', rfl⟩ := hj
        exact (hn (Finset.mem_map.mpr ⟨(i, j'), Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hf.lt_iff_lt.mp (Finset.mem_filter.mp hij).2⟩, rfl⟩)).elim
      · simp only [p, coordinateDiagonalParameters_outside f y hj, map_one]
      · simp only [p, coordinateDiagonalParameters_outside f x hi, map_one, MonoidHom.one_apply]
      · simp only [p, coordinateDiagonalParameters_outside f x hi, map_one, MonoidHom.one_apply]
    _ = _ := by
      rw [Finset.prod_map]
      apply Finset.prod_congr rfl
      rintro ⟨i, j'⟩ _
      change H (coordinateDiagonalParameters f x (f i)) (coordinateDiagonalParameters f y (f j')) = _
      simp only [coordinateDiagonalParameters_inside]

/-- The untwisted torus pairing of two tuples of determinant powers. -/
theorem torusPairing_determinantPowers (t : Fin s → ℤ) (x y : Fˣ) :
    torusPairing H 0 (fun i => x ^ t i) (fun i => y ^ t i) = H x y ^ paddingCrossExponent t := by
  rw [torusPairing_apply, zpow_zero, mul_one]
  simp only [map_zpow, MonoidHom.zpow_apply, ← zpow_mul]
  rw [prod_const_zpow, Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
  rfl

/-- The forward block term, tail torus term and inverse determinant term give the full
padding exponent. -/
theorem paddingExponent_snoc_eq_retained {s : ℕ} (t : Fin s → ℤ) (z : ℤ) (ht : ∑ i, Fin.snoc t z i = -1) :
    paddingExponent (Fin.snoc t z) = paddingCrossExponent t + (∑ i, t i) - (1 + ∑ i, t i) ^ 2 := by
  have hz : z = -1 - ∑ i, t i := by
    simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last] at ht
    omega
  rw [paddingExponent, paddingCrossExponent_snoc, hz]
  ring

end Langlands.KazhdanPatterson
