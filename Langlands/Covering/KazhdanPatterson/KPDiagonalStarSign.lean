import Langlands.Covering.KazhdanPatterson.KPCharacterLift
import Langlands.Covering.KazhdanPatterson.KPExceptionalLocalComponentProof
import Langlands.Covering.KazhdanPatterson.KPQuadraticHilbertPairing

/-! # The star sign on the diagonal torus -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear.Iwasawa LocalClassField _root_.Polynomial KTheory
open NormalizedTwoCocycle.Extension (inl sectionMap)

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [NeZero (2 : F)]

private theorem unitsInt_eq_of_eq_one_iff {a b : ℤˣ} (h : a = 1 ↔ b = 1) : a = b := by
  rcases Int.units_eq_one_or a with ha | ha
  · exact ha.trans (h.mp ha).symm
  · rcases Int.units_eq_one_or b with hb | hb
    · have h' := ha.symm.trans (h.mpr hb)
      exact False.elim ((by decide : (-1 : ℤˣ) ≠ 1) h')
    · exact ha.trans hb.symm

private theorem kpStarSignFactor_linear (r : ℕ) (χ : F[X]) (a b : Fˣ)
    (hb : (-1) ^ r * aeval (-(a : F)) χ / (2 * (a : F)) = (b : F)) :
    kpStarSignFactor r χ (X - C (a : F)) = hilbertSymbol F a b := by
  let P := X - C (a : F)
  have hP : Irreducible P := irreducible_X_sub_C _
  let _ : Fact (Irreducible P) := ⟨hP⟩
  let _ : FiniteDimensional F (AdjoinRoot P) := (AdjoinRoot.powerBasis hP.ne_zero).finite
  let _ := LocalField.FiniteExtension.normedField F (AdjoinRoot P)
  let _ := LocalField.FiniteExtension.valuativeRel F (AdjoinRoot P)
  have := LocalField.FiniteExtension.isLocalField F (AdjoinRoot P)
  have : NeZero (2 : AdjoinRoot P) :=
    ⟨fun h => two_ne_zero ((algebraMap F (AdjoinRoot P)).injective
      (by rw [map_ofNat, map_zero]; exact h))⟩
  let x := AdjoinRoot.root P
  let y := (-1) ^ r * aeval (-x) χ / (2 * x)
  let e : AdjoinRoot P →ₐ[F] F := AdjoinRoot.liftAlgHom P (Algebra.ofId F F) (a : F)
    (by simp [P])
  have hx : e x = (a : F) := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hy : e y = (b : F) := by
    dsimp only [y]
    rw [map_div₀, map_mul, map_pow, map_neg, map_one, ← aeval_algHom_apply, map_neg,
      map_mul, map_ofNat, hx, hb]
  have hx₀ : x ≠ 0 := fun h => a.ne_zero (by rw [← hx, h, map_zero])
  have hy₀ : y ≠ 0 := fun h => b.ne_zero (by rw [← hy, h, map_zero])
  change kpStarSignFactor r χ P = _
  rw [kpStarSignFactor, dite_eq_left hP]
  change (if h : x ≠ 0 ∧ y ≠ 0 then
    hilbertSymbol (AdjoinRoot P) (Units.mk0 x h.1) (Units.mk0 y h.2) else 1) = _
  rw [dite_eq_left ⟨hx₀, hy₀⟩]
  apply unitsInt_eq_of_eq_one_iff
  rw [hilbertSymbol_eq_one_iff, hilbertSymbol_eq_one_iff]
  simp only [Units.val_mk0]
  constructor
  · rintro ⟨u, v, huv⟩
    refine ⟨e u, e v, ?_⟩
    simpa only [map_sub, map_pow, map_mul, hx, hy] using congrArg e huv
  · rintro ⟨u, v, huv⟩
    refine ⟨algebraMap F (AdjoinRoot P) u, algebraMap F (AdjoinRoot P) v, e.injective ?_⟩
    change e (_ ^ 2 - x * _ ^ 2) = e y
    simpa only [map_sub, map_pow, map_mul, hx, hy, AlgHom.commutes,
      Algebra.algebraMap_self_apply] using huv

private theorem hilbertSymbol_add_pair (a b s : Fˣ) (hs : (s : F) = (a : F) + (b : F)) :
    hilbertSymbol F ((-1) * a * b) s = hilbertSymbol F a b := by
  have huv : (1 : F) - (↑(a / s) : F) = (↑(b / s) : F) := by
    simp only [Units.val_div_eq_div_val]
    field_simp [s.ne_zero]
    linear_combination hs
  have hu : (↑(a / s) : F) ≠ 1 := by
    intro h
    exact (b / s).ne_zero (by rw [← huv, h, sub_self])
  have hv : Units.mk0 (1 - (↑(a / s) : F)) (sub_ne_zero.2 hu.symm) = b / s :=
    Units.ext huv
  have h := hilbertSymbol_one_sub (a / s) hu
  rw [hv] at h
  simp only [div_eq_mul_inv, hilbertSymbol_mul_left, map_mul, hilbertSymbol_inv_left,
    hilbertSymbol_inv_right] at h
  rw [hilbertSymbol_comm s b, hilbertSymbol_self s, hilbertSymbol_comm s (-1)] at h
  rw [hilbertSymbol_mul_left, hilbertSymbol_mul_left]
  calc
    _ = (hilbertSymbol F a b * hilbertSymbol F a b) *
          (hilbertSymbol F (-1) s * hilbertSymbol F a s * hilbertSymbol F b s) := by
      rw [hilbertSymbol_mul_self, one_mul]
    _ = hilbertSymbol F a b * ((hilbertSymbol F a b * hilbertSymbol F b s) *
          (hilbertSymbol F a s * hilbertSymbol F (-1) s)) := by ac_rfl
    _ = _ := by rw [h, mul_one]

private theorem prod_ordered_pairs {r : ℕ} {A : Type*} [CommMonoid A]
    (f : Fin r → Fin r → A) (hf : ∀ i, f i i = 1) :
    (∏ i, ∏ j, f i j) = ∏ p : KPIndexPair r, f p.1.1 p.1.2 * f p.1.2 p.1.1 := by
  classical
  have hswap :
      (∏ p : Fin r × Fin r, if p.2 < p.1 then f p.1 p.2 else 1) =
        ∏ p : Fin r × Fin r, if p.1 < p.2 then f p.2 p.1 else 1 :=
    Fintype.prod_equiv (Equiv.prodComm _ _) _ _ fun _ => rfl
  rw [← Fintype.prod_prod_type' f]
  calc
    _ = ∏ p : Fin r × Fin r, (if p.1 < p.2 then f p.1 p.2 else 1) *
          (if p.2 < p.1 then f p.1 p.2 else 1) := by
      apply Finset.prod_congr rfl
      intro ⟨i, j⟩ _
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp [hij, hij.asymm]
      · simp [hf]
      · simp [hji, hji.asymm]
    _ = _ := by
      rw [Finset.prod_mul_distrib, hswap, ← Finset.prod_filter, ← Finset.prod_filter,
        ← Finset.prod_mul_distrib]
      exact Finset.prod_subtype _ (by simp) _

/-- The product of quadratic Hilbert symbols over the increasing pairs of diagonal entries. -/
def kpDiagonalStarSign {r : ℕ} (t : Fin r → Fˣ) : ℤˣ :=
  ∏ p : KPIndexPair r, hilbertSymbol F (t p.1.1) (t p.1.2)

/-- The sign on a diagonal matrix agrees with the pair product when the pairwise sums are
nonzero. -/
theorem kpStarSign_diagonalUnits {r : ℕ} (t : Fin r → Fˣ)
    (ht : ∀ i j, i ≠ j → (t i : F) + (t j : F) ≠ 0) :
    kpStarSign (diagonalUnits t) = kpDiagonalStarSign t := by
  classical
  unfold kpDiagonalStarSign
  let χ := (diagonalUnits t : Matrix (Fin r) (Fin r) F).charpoly
  let R := kpRootSumDiscriminant (diagonalUnits t : Matrix (Fin r) (Fin r) F)
  let d (i j : Fin r) : Fˣ :=
    if h : i ≠ j then Units.mk0 ((t i : F) + (t j : F)) (ht i j h) else 1
  have hχ : χ = ∏ j, (X - C (t j : F)) := by
    dsimp only [χ]
    rw [diagonalUnits_val, Matrix.charpoly_diagonal]
  have hFactors : UniqueFactorizationMonoid.normalizedFactors χ =
      Finset.univ.val.map (fun j => X - C (t j : F)) := by
    rw [hχ, Finset.prod_eq_multiset_prod, UniqueFactorizationMonoid.normalizedFactors_prod_eq]
    · rw [Multiset.map_map]
      apply Multiset.map_congr rfl
      intro j _
      exact (normalize_eq_self_iff_monic (irreducible_X_sub_C (t j : F)).ne_zero).mpr
        (monic_X_sub_C _)
    · intro p hp
      obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp hp
      exact irreducible_X_sub_C (t j : F)
  have hEval (i : Fin r) :
      (-1) ^ r * aeval (-(t i : F)) χ / (2 * (t i : F)) = (↑(∏ j, d i j) : F) := by
    rw [hχ, map_prod]
    have hEntry (j : Fin r) : aeval (-(t i : F)) (X - C (t j : F)) =
        -((t i : F) + (t j : F)) := by simp; ring
    simp_rw [hEntry]
    rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin, ← mul_assoc, ← mul_pow,
      show (-1 : F) * (-1) = 1 by norm_num, one_pow, one_mul]
    apply (div_eq_iff (mul_ne_zero two_ne_zero (t i).ne_zero)).2
    rw [Units.coe_prod]
    rw [← Finset.mul_prod_erase Finset.univ (fun j => (t i : F) + (t j : F))
        (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j => (d i j : F)) (Finset.mem_univ i)]
    rw [← two_mul, show (d i i : F) = 1 by simp [d], one_mul, mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    simp [d, (Finset.mem_erase.mp hj).1.symm]
  have hRprod : R = ↑(∏ p : KPIndexPair r, d p.1.1 p.1.2) := by
    dsimp only [R]
    rw [diagonalUnits_val, kpRootSumDiscriminant_diagonal, Units.coe_prod]
    exact Finset.prod_congr rfl fun p _ => by simp [d, ne_of_lt p.2]
  have hR : R ≠ 0 := hRprod.symm ▸ (∏ p : KPIndexPair r, d p.1.1 p.1.2).ne_zero
  have hRunit : Units.mk0 R hR = ∏ p : KPIndexPair r, d p.1.1 p.1.2 := Units.ext hRprod
  change ((UniqueFactorizationMonoid.normalizedFactors χ).map (kpStarSignFactor r χ)).prod *
    (if h : R ≠ 0 then hilbertSymbol F (-1) (Units.mk0 R h) else 1) = _
  rw [hFactors, Multiset.map_map, dite_eq_left hR, hRunit]
  change (∏ i, kpStarSignFactor r χ (X - C (t i : F))) *
    hilbertSymbol F (-1) (∏ p : KPIndexPair r, d p.1.1 p.1.2) = _
  have hSymbols : (∏ i, kpStarSignFactor r χ (X - C (t i : F))) =
      ∏ i, ∏ j, hilbertSymbol F (t i) (d i j) := by
    apply Finset.prod_congr rfl
    intro i _
    rw [kpStarSignFactor_linear r χ (t i) _ (hEval i), map_prod]
  rw [hSymbols, prod_ordered_pairs _ (fun i => by simp [d]), map_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p _
  obtain ⟨⟨i, j⟩, hij⟩ := p
  have hd : d j i = d i j := Units.ext (by simp [d, ne_of_lt hij, ne_of_gt hij, add_comm])
  dsimp only
  rw [hd]
  calc
    _ = hilbertSymbol F ((-1) * t i * t j) (d i j) := by
      rw [hilbertSymbol_mul_left, hilbertSymbol_mul_left]
      ac_rfl
    _ = _ := hilbertSymbol_add_pair (t i) (t j) (d i j) (by simp [d, ne_of_lt hij])

omit [NeZero (2 : F)] in
/-- The corrected star lift of a diagonal element with distinct `n`-th powers of its entries
is the distinguished section at its `n`-th power. -/
theorem kpTwistedStarMap_diagonalUnits {r n : ℕ} [NeZero n] (hn : (n : F) ≠ 0)
    (hζ : (primitiveRoots n F).Nonempty)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
    (hK : ∀ t u : Fin r → Fˣ, K (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u)
    (t : Fin r → Fˣ) (ht : Function.Injective (t ^ n)) :
    kpTwistedStarMap hn K H c (diagonalUnits t) =
      sectionMap (K.pointwiseMul (determinantTwist H c)) (diagonalUnits (t ^ n)) := by
  classical
  let σ := K.pointwiseMul (determinantTwist H c)
  let d := diagonalDeterminant t
  let w := ∏ p : KPIndexPair r, H (t p.1.1) (t p.1.2) ^ n.choose 2
  let z := H d d ^ (c * (n.choose 2 : ℤ))
  have hσ (u v : Fin r → Fˣ) :
      σ (diagonalUnits u, diagonalUnits v) = torusPairing H c u v := by
    dsimp only [σ]
    rw [CentralTwoCocycle.pointwiseMul_apply, hK, determinantTwist_apply,
      determinant_diagonalUnits, determinant_diagonalUnits, torusPairing_apply,
      zpow_zero, mul_one, torusPairing_apply]
    rfl
  have hPair : torusPairing H c t t ^ n.choose 2 = w * z := by
    rw [torusPairing_apply, mul_pow, ← Finset.prod_pow]
    change _ * ((H d d ^ c) ^ n.choose 2) = w * (H d d ^ (c * (n.choose 2 : ℤ)))
    rw [← zpow_natCast (H d d ^ c), ← zpow_mul]
    congr 1
    exact Finset.prod_subtype _ (by simp) _
  have hPow : kpNthPowerLift σ n (diagonalUnits t) =
      inl σ (w * z) * sectionMap σ (diagonalUnits (t ^ n)) := by
    rw [kpNthPowerLift, sectionMap_diagonalUnits_pow σ H c hσ, hPair]
  have hCorrection : kpDeterminantStarCorrection H c (diagonalUnits t) = z⁻¹ := by
    dsimp only [kpDeterminantStarCorrection, z, d]
    rw [determinant_diagonalUnits, Nat.choose_two_right, zpow_neg]
  have hCombine (s : rootsOfUnity n F) :
      inl σ z⁻¹ * (inl σ s * kpNthPowerLift σ n (diagonalUnits t)) =
        inl σ (s * w) * sectionMap σ (diagonalUnits (t ^ n)) := by
    calc
      _ = inl σ (z⁻¹ * (s * (w * z))) * sectionMap σ (diagonalUnits (t ^ n)) := by
        simp only [hPow, map_mul, mul_assoc]
      _ = _ := by
        rw [← mul_assoc s w z, mul_comm (s * w) z, ← mul_assoc z⁻¹ z, inv_mul_cancel, one_mul]
  change inl σ (kpDeterminantStarCorrection H c (diagonalUnits t)) *
    kpStarMap hn σ (diagonalUnits t) = _
  rw [hCorrection, kpStarMap]
  by_cases he : Even n
  · rw [dite_eq_left he]
    have : NeZero (2 : F) := ⟨fun h => hn (by
      obtain ⟨m, hm⟩ := he
      rw [show n = 2 * m by omega, Nat.cast_mul, Nat.cast_ofNat, h, zero_mul])⟩
    have hSum (i j : Fin r) (hij : i ≠ j) : (t i : F) + (t j : F) ≠ 0 := by
      intro h
      apply hij (ht ?_)
      have hOpp : (t i : F) = -(t j : F) := eq_neg_of_add_eq_zero_left h
      apply Units.ext
      change (↑(t i ^ n) : F) = (↑(t j ^ n) : F)
      rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hOpp, he.neg_pow]
    have hChoose : n.choose 2 = n / 2 * (n - 1) := by
      obtain ⟨m, hm⟩ := he
      rw [show n = 2 * m by omega, Nat.choose_two_right,
        show 2 * m * (2 * m - 1) = 2 * (m * (2 * m - 1)) by ring]
      simp only [Nat.mul_div_cancel_left _ two_pos]
    have hn0 : n ≠ 0 := NeZero.ne n
    have hPred : n - 1 = 2 * (n / 2 - 1) + 1 := by
      obtain ⟨m, hm⟩ := he
      omega
    have hw : w = kpSignRootOfUnity he (kpStarSign (diagonalUnits t)) := by
      rw [kpStarSign_diagonalUnits t hSum, kpDiagonalStarSign, map_prod]
      apply Finset.prod_congr rfl
      intro p _
      rw [hChoose, pow_mul, kpHilbertPairing_pow_half he hζ H hH]
      change kpSignRootOfUnity he _ ^ (n - 1) = _
      rw [hPred, pow_succ, pow_mul, ← map_pow, Int.units_sq, map_one, one_pow, one_mul]
    rw [hCombine, hw, ← map_mul, ← pow_two, Int.units_sq, map_one, map_one, one_mul]
  · rw [dite_eq_right he]
    obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp he
    have hChoose : n.choose 2 = n * m := by
      rw [Nat.choose_two_right, show n - 1 = 2 * m by omega,
        show n * (2 * m) = 2 * (n * m) by ring, Nat.mul_div_cancel_left _ two_pos]
    have hw : w = 1 := by
      simp [w, hChoose, pow_mul, hA]
    simpa only [one_mul, hw, map_one] using hCombine (1 : rootsOfUnity n F)

end Langlands.KazhdanPatterson
