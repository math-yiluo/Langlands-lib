import Langlands.Endoscopy.Weighted.TameEquivariance

/-! # Equivariance of the multiplicative sections of the tame graded lines -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open LocalGalois.Separable Henniart.Laumon IsLocalRing

universe u v

/-- A ring homomorphism into a field carries integral powers of units to
integral powers of their images. -/
private theorem map_units_zpow {R S : Type*} [CommRing R] [Field S] (f : R →+* S)
    (U : Rˣ) (n : ℤ) : f ((U ^ n : Rˣ) : R) = f (U : R) ^ n := by
  have h := congrArg Units.val (map_zpow (Units.map f.toMonoidHom) U n)
  simpa only [Units.val_zpow_eq_zpow_val, Units.coe_map, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass] using h

/-- Two `K`-th roots of unity in a local ring with the same residue coincide
when `K` is nonzero in the residue field. -/
private theorem eq_of_pow_eq_one_of_residue_eq {R : Type*} [CommRing R] [IsLocalRing R]
    {a b : R} {K : ℕ} (ha : a ^ K = 1) (hb : b ^ K = 1) (hK : (K : ResidueField R) ≠ 0)
    (hab : residue R a = residue R b) : a = b := by
  have hK0 : K ≠ 0 := by
    rintro rfl
    exact hK Nat.cast_zero
  have hua : residue R a ≠ 0 :=
    (residue_ne_zero_iff_isUnit a).mpr (IsUnit.of_pow_eq_one ha hK0)
  have hS : IsUnit (∑ i ∈ Finset.range K, a ^ i * b ^ (K - 1 - i)) := by
    rw [← residue_ne_zero_iff_isUnit, RingHom.map_geom_sum₂, ← hab, geom_sum₂_self]
    exact mul_ne_zero hK (pow_ne_zero _ hua)
  have h := geom_sum₂_mul a b K
  rw [ha, hb, sub_self] at h
  exact sub_eq_zero.mp (hS.mul_right_eq_zero.mp h)

/-- The integer `q ^ m - 1` is `-1` in a finite field with `q` elements
whenever `m` is positive. -/
private theorem card_pow_sub_one_cast {k : Type*} [Field k] [Finite k] {m : ℕ} (hm : 0 < m) :
    ((Nat.card k ^ m - 1 : ℕ) : k) = -1 := by
  have hq : (Nat.card k : k) = 0 := by
    have := Fintype.ofFinite k
    rw [Nat.card_eq_fintype_card]
    exact Nat.cast_card_eq_zero k
  rw [Nat.cast_sub (Nat.one_le_pow _ _ Nat.card_pos), Nat.cast_pow, hq, zero_pow hm.ne',
    Nat.cast_one, zero_sub]

variable {k : Type v} [Field k] [Finite k] {F : Type u} [Field F]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F}

/-- For a tame index `e` and positive `m`, `m'`, the integer
`e * (q ^ m - 1) * (q ^ m' - 1)` is nonzero in the residue field of the
maximal unramified extension. -/
private theorem tame_order_ne_zero (B : TameFrame A) (e : TameIndex (ringChar k))
    {m m' : ℕ} (hm : 0 < m) (hm' : 0 < m') :
    ((e.val * (Nat.card k ^ m - 1) * (Nat.card k ^ m' - 1) : ℕ) :
      ResidueField (fixedFieldIntegers F)) ≠ 0 := by
  have hk : ((e.val * (Nat.card k ^ m - 1) * (Nat.card k ^ m' - 1) : ℕ) : k) ≠ 0 := by
    rw [Nat.cast_mul, Nat.cast_mul, card_pow_sub_one_cast hm, card_pow_sub_one_cast hm',
      mul_neg_one, mul_neg_one, neg_neg]
    exact fun h => e.property.2 ((ringChar.spec k e.val).mp h)
  intro h
  apply hk
  apply (algebraMap k (AlgebraicClosure k)).injective
  rw [map_natCast, map_zero, ← map_natCast B.residue, h, map_zero]

/-- The section at a tame depth `r = n / e` is `π_e ^ n [z]` inside the tame field. -/
private theorem sectionAt_eq {B : TameFrame A} (P : TameGrading B)
    (r : ℚ) (hr : ¬ ringChar k ∣ r.den) (z : AlgebraicClosure k) :
    (P.sectionAt r hr z).val =
      B.rootElement (tameDen r hr) ^ r.num * B.fromUnramified (P.teich z).val := by
  have hzpow : ∀ (x : B.tameField) (n : ℤ),
      ((x ^ n : B.tameField) : SeparableClosure F) = (x : SeparableClosure F) ^ n :=
    fun x n => map_zpow₀ B.tameField.val x n
  apply Subtype.ext
  rw [P.sectionAt_val, IntermediateField.coe_mul, hzpow, TameFrame.power,
    fixedFieldToSepClosure_apply]
  rfl

/-- The chosen root `π_e` is nonzero. -/
private theorem rootElement_ne_zero (B : TameFrame A) (e : TameIndex (ringChar k)) :
    B.rootElement e ≠ 0 := by
  intro h
  have hπ : A.uniformizer ≠ 0 := by
    intro h0
    have := A.ord_uniformizer
    rw [h0, FML.ord_zero] at this
    exact WithTop.top_ne_coe this
  apply hπ
  apply (algebraMap F (SeparableClosure F)).injective
  rw [← B.root_pow e, map_zero]
  have h' : (B.rootElement e : SeparableClosure F) = 0 := by rw [h]; rfl
  change (B.rootElement e : SeparableClosure F) ^ e.val = 0
  rw [h', zero_pow e.property.1.ne']

/-- The ratio `σ(π_e) / π_e` of a field automorphism is an `e`-th root of unity. -/
private theorem root_ratio_pow (B : TameFrame A) (σ : Gal(B.tameField/F))
    (e : TameIndex (ringChar k)) (u : fixedFieldIntegers F)
    (hu : σ (B.rootElement e) = B.fromUnramified u.val * B.rootElement e) :
    u ^ e.val = 1 := by
  have hpow : B.rootElement e ^ e.val = algebraMap F B.tameField A.uniformizer := by
    apply Subtype.ext
    rw [IntermediateField.coe_pow, IntermediateField.coe_algebraMap_apply]
    exact B.root_pow e
  have h1 : σ (B.rootElement e) ^ e.val = B.rootElement e ^ e.val := by
    rw [← map_pow, hpow, AlgEquiv.commutes]
  rw [hu, mul_pow] at h1
  have h2 : B.fromUnramified u.val ^ e.val = 1 :=
    mul_right_cancel₀ (pow_ne_zero _ (rootElement_ne_zero B e)) (h1.trans (one_mul _).symm)
  rw [← map_pow] at h2
  have h3 : (u.val ^ e.val : inertiaFixedField F) = 1 :=
    (B.fromUnramified : inertiaFixedField F →+* B.tameField).injective
      (h2.trans (map_one _).symm)
  apply Subtype.ext
  rw [SubmonoidClass.coe_pow, h3, OneMemClass.coe_one]

/-- The image under an automorphism of a root of unity of the maximal
unramified extension is a root of unity of the same order. -/
private theorem image_pow_eq_one (B : TameFrame A) (σ : Gal(B.tameField/F))
    (x y : fixedFieldIntegers F) (N : ℕ) (hx : x ^ N = 1)
    (hy : σ (B.fromUnramified x.val) = B.fromUnramified y.val) :
    y ^ N = 1 := by
  have h : B.fromUnramified (y.val ^ N) = B.fromUnramified 1 := by
    rw [map_pow, map_one, ← hy, ← map_pow, ← map_pow, ← SubmonoidClass.coe_pow, hx,
      OneMemClass.coe_one, map_one, map_one]
  apply Subtype.ext
  rw [SubmonoidClass.coe_pow, OneMemClass.coe_one]
  exact (B.fromUnramified : inertiaFixedField F →+* B.tameField).injective h

/-- **Equivariance of the tame sections.** If `σ` realizes the tame operator
`τ`, then `σ` carries the section `π_e ^ n [z]` at a tame depth `n / e` to the
section of `τ.onGrade r z`, for every coefficient `z` and every sign of `n`. -/
theorem tameEquivariance : TameEquivarianceStatement.{u, v} := by
  intro k _ _ F _ _ _ _ A B P τ σ hσ r hr z
  rw [sectionAt_eq, sectionAt_eq]
  by_cases hz : z = 0
  · subst hz
    rw [map_zero, P.teich_zero, ZeroMemClass.coe_zero, map_zero, mul_zero, map_zero]
  obtain ⟨y, hy, hyr⟩ := hσ.1 (P.teich z)
  obtain ⟨u, hu, hur⟩ := hσ.2 (tameDen r hr)
  rw [P.residue_teich] at hyr
  have hue := root_ratio_pow B σ (tameDen r hr) u hu
  obtain ⟨m, hm, hmz⟩ := P.teich_order z hz
  have hyN := image_pow_eq_one B σ _ y _ hmz hy
  have hz' : τ.onGrade r z ≠ 0 := fun h =>
    hz (τ.onGrade_injective r (h.trans (map_zero _).symm))
  obtain ⟨m', hm', hmz'⟩ := P.teich_order (τ.onGrade r z) hz'
  -- Compare `u ^ n * y` with the representative of `ζ_e ^ n * γ z`; both are
  -- roots of unity of order prime to `p` with the same residue.
  let U : (fixedFieldIntegers F)ˣ :=
    (IsUnit.of_pow_eq_one hue (tameDen r hr).property.1.ne').unit
  have hU : (U : fixedFieldIntegers F) = u := IsUnit.unit_spec _
  have hUe : U ^ (tameDen r hr).val = 1 :=
    Units.ext (by rw [Units.val_pow_eq_pow_val, hU, hue, Units.val_one])
  have hUn : (U ^ r.num) ^ (tameDen r hr).val = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hUe, one_zpow]
  have hwK : (((U ^ r.num : (fixedFieldIntegers F)ˣ) : fixedFieldIntegers F) * y) ^
      ((tameDen r hr).val * (Nat.card k ^ m - 1) * (Nat.card k ^ m' - 1)) = 1 := by
    rw [mul_pow, ← Units.val_pow_eq_pow_val, pow_mul, pow_mul, hUn, one_pow, one_pow,
      Units.val_one, one_mul, mul_comm (tameDen r hr).val, pow_mul, pow_mul, hyN, one_pow,
      one_pow]
  have htK : P.teich (τ.onGrade r z) ^
      ((tameDen r hr).val * (Nat.card k ^ m - 1) * (Nat.card k ^ m' - 1)) = 1 := by
    rw [mul_comm, pow_mul, hmz', one_pow]
  have hres : residue (fixedFieldIntegers F)
      (((U ^ r.num : (fixedFieldIntegers F)ˣ) : fixedFieldIntegers F) * y) =
      residue (fixedFieldIntegers F) (P.teich (τ.onGrade r z)) := by
    apply B.residue.injective
    rw [P.residue_teich, τ.onGrade_apply r hr, map_mul, map_mul, map_units_zpow, map_zpow₀,
      hU, hur, hyr]
  have hwt := eq_of_pow_eq_one_of_residue_eq hwK htK
    (tame_order_ne_zero B (tameDen r hr) hm hm') hres
  have hw : ((((U ^ r.num : (fixedFieldIntegers F)ˣ) : fixedFieldIntegers F) * y :
      fixedFieldIntegers F) : inertiaFixedField F) = (u : inertiaFixedField F) ^ r.num * y := by
    rw [MulMemClass.coe_mul]
    have := map_units_zpow (fixedFieldIntegers F).subtype U r.num
    rw [ValuationSubring.subtype_apply, ValuationSubring.subtype_apply, hU] at this
    rw [this]
  rw [← hwt, hw, map_mul, map_zpow₀, map_mul, map_zpow₀, hu, hy, mul_zpow,
    mul_comm (B.fromUnramified u.val ^ r.num), mul_assoc]

end Langlands.Endoscopy.Weighted
