import Langlands.Covering.KazhdanPatterson.KPRankOneIdentityResidueStatement
import Langlands.Covering.KazhdanPatterson.KPIntertwiningCoordinates
import Langlands.Covering.KazhdanPatterson.KPRootPowerWeyl
import Langlands.Covering.KazhdanPatterson.KPAbsoluteTorusCharacter
import Langlands.Covering.KazhdanPatterson.KPRankOneCell

/-! # Root-group power lifts and the rank-one Gauss decomposition on the cover -/

noncomputable section

namespace Langlands.KazhdanPatterson

open scoped NNReal

open GeneralLinear (BlockShape permutation transvectionUnit upperUnipotent InversionRoot
  IsInversionRoot inversionCoordinates)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection projection_sectionMap sectionMap)

attribute [local instance] trivialCoefficientAction

universe u

section Matrices

variable {F : Type u} [Field F] {r : ℕ}

theorem transvectionUnit_mul_transvectionUnit {i j : Fin r} (hij : i ≠ j) (a b : F) :
    transvectionUnit i j hij a * transvectionUnit i j hij b = transvectionUnit i j hij (a + b) :=
  Units.ext (Matrix.transvection_mul_transvection_same i j hij a b)

theorem inv_transvectionUnit {i j : Fin r} (hij : i ≠ j) (a : F) :
    (transvectionUnit i j hij a)⁻¹ = transvectionUnit i j hij (-a) :=
  Units.ext rfl

theorem transvectionUnit_pow {i j : Fin r} (hij : i ≠ j) (a : F) (e : ℕ) :
    transvectionUnit i j hij a ^ e = transvectionUnit i j hij ((e : F) * a) := by
  induction e with
  | zero =>
    apply Units.ext
    simp [transvectionUnit, Matrix.transvection]
  | succ e ih =>
    rw [pow_succ, ih, transvectionUnit_mul_transvectionUnit, Nat.cast_succ, add_mul, one_mul]

/-- Conjugation of a transvection by a diagonal matrix rescales its parameter. -/
theorem diagonalUnits_conj_transvectionUnit (t : Fin r → Fˣ) {i j : Fin r} (hij : i ≠ j) (a : F) :
    diagonalUnits t * transvectionUnit i j hij a * (diagonalUnits t)⁻¹ =
      transvectionUnit i j hij ((t i : F) * a * ((t j)⁻¹ : Fˣ)) := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, ← map_inv, GeneralLinear.Iwasawa.diagonalUnits_val,
    GeneralLinear.Iwasawa.diagonalUnits_val]
  change Matrix.diagonal (fun k => (t k : F)) * Matrix.transvection i j a *
      Matrix.diagonal (fun k => ((t⁻¹) k : F)) = Matrix.transvection i j _
  ext p q
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
    Pi.inv_apply]
  by_cases hpq : p = q
  · subst q
    have hne : ¬ (i = p ∧ j = p) := fun h => hij (h.1.trans h.2.symm)
    simp [hne]
  · by_cases hp : i = p ∧ j = q
    · obtain ⟨rfl, rfl⟩ := hp
      simp [hpq]
    · simp [hpq, hp]

/-- Conjugation of a transvection by a permutation matrix permutes its indices. -/
theorem permutation_conj_transvectionUnit (w : Equiv.Perm (Fin r)) {i j : Fin r} (hij : i ≠ j)
    (a : F) :
    permutation r F w * transvectionUnit i j hij a * (permutation r F w)⁻¹ =
      transvectionUnit (w i) (w j) (w.injective.ne hij) a := by
  apply Units.ext
  ext p q
  change (permutation r F w * transvectionUnit i j hij a * (permutation r F w)⁻¹) p q =
    Matrix.transvection (w i) (w j) a p q
  rw [GeneralLinear.permutation_conjugate_entry]
  change Matrix.transvection i j a (w⁻¹ p) (w⁻¹ q) = Matrix.transvection (w i) (w j) a p q
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
    EmbeddingLike.apply_eq_iff_eq]
  have h1 : (i = w⁻¹ p ↔ w i = p) := by
    rw [Equiv.Perm.inv_def, Equiv.eq_symm_apply]
  have h2 : (j = w⁻¹ q ↔ w j = q) := by
    rw [Equiv.Perm.inv_def, Equiv.eq_symm_apply]
  simp only [h1, h2]

end Matrices

section Lifts

variable {F : Type u} [Field F] {s n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F))

private theorem ker_pow (z : σ.Extension) (hz : z ∈ (projection σ).ker) : z ^ n = 1 :=
  σ.ker_projection_pow n (fun a => Subtype.ext a.property) z hz

/-- Two power lifts are conjugate when the underlying root matrices with the
    divided parameters are conjugate by the projection. -/
theorem conj_kpTransvectionPowerLift {i j k l : Fin (s + 1)} (hij : i ≠ j) (hkl : k ≠ l)
    (x : σ.Extension) (a b : F)
    (h : projection σ x * transvectionUnit i j hij ((n : F)⁻¹ * a) * (projection σ x)⁻¹ =
      transvectionUnit k l hkl ((n : F)⁻¹ * b)) :
    x * kpTransvectionPowerLift σ hij a * x⁻¹ = kpTransvectionPowerLift σ hkl b := by
  unfold kpTransvectionPowerLift
  rw [← conj_pow]
  apply pow_eq_of_map_eq_of_central_kernel n (projection σ) σ.ker_projection_le_center
    (ker_pow σ)
  rw [map_mul, map_mul, map_inv, projection_sectionMap, projection_sectionMap, h]

theorem inv_kpTransvectionPowerLift {i j : Fin (s + 1)} (hij : i ≠ j) (a : F) :
    (kpTransvectionPowerLift σ hij a)⁻¹ = kpTransvectionPowerLift σ hij (-a) := by
  unfold kpTransvectionPowerLift
  rw [← inv_pow]
  apply pow_eq_of_map_eq_of_central_kernel n (projection σ) σ.ker_projection_le_center
    (ker_pow σ)
  rw [map_inv, projection_sectionMap, projection_sectionMap, inv_transvectionUnit, mul_neg]

/-- Conjugation by a lift of a diagonal matrix rescales the parameter of a power lift. -/
theorem conj_kpTransvectionPowerLift_of_diagonal {x : σ.Extension} {t : Fin (s + 1) → Fˣ}
    (hx : projection σ x = diagonalUnits t) {i j : Fin (s + 1)} (hij : i ≠ j) (a : F) :
    x * kpTransvectionPowerLift σ hij a * x⁻¹ =
      kpTransvectionPowerLift σ hij ((t i : F) * a * ((t j)⁻¹ : Fˣ)) := by
  apply conj_kpTransvectionPowerLift
  rw [hx, diagonalUnits_conj_transvectionUnit]
  congr 1
  ring

/-- Conjugation by a lift of a permutation matrix permutes the indices of a power lift. -/
theorem conj_kpTransvectionPowerLift_of_permutation {x : σ.Extension}
    {w : Equiv.Perm (Fin (s + 1))} (hx : projection σ x = permutation (s + 1) F w)
    {i j : Fin (s + 1)} (hij : i ≠ j) (a : F) :
    x * kpTransvectionPowerLift σ hij a * x⁻¹ =
      kpTransvectionPowerLift σ (w.injective.ne hij) a := by
  apply conj_kpTransvectionPowerLift
  rw [hx, permutation_conj_transvectionUnit]

variable (hn : (n : F) ≠ 0)

include hn in
/-- For a positive root, the power lift is the canonical lift of the upper unipotent group. -/
theorem kpTransvectionPowerLift_eq_kpUpperUnipotentLift {i j : Fin (s + 1)} (hij : i < j)
    (a : F) :
    kpTransvectionPowerLift σ hij.ne a =
      kpUpperUnipotentLift σ hn ⟨transvectionUnit i j hij.ne a,
        transvectionUnit_mem_upperUnipotent hij a⟩ := by
  have hpow : (⟨transvectionUnit i j hij.ne a, transvectionUnit_mem_upperUnipotent hij a⟩ :
      upperUnipotent (s + 1) F) =
      ⟨transvectionUnit i j hij.ne ((n : F)⁻¹ * a),
        transvectionUnit_mem_upperUnipotent hij _⟩ ^ n := by
    apply Subtype.ext
    rw [SubgroupClass.coe_pow, transvectionUnit_pow, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  rw [hpow, map_pow, kpTransvectionPowerLift]
  apply pow_eq_of_map_eq_of_central_kernel n (projection σ) σ.ker_projection_le_center
    (ker_pow σ)
  rw [projection_sectionMap, projection_kpUpperUnipotentLift]

end Lifts

section Simple

variable {F : Type u} [Field F] {s n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F))

theorem simpleSwap_castSucc_ne_succ (i : Fin s) : i.castSucc ≠ i.succ :=
  (Fin.castSucc_lt_succ (i := i)).ne

/-- Power lifts only depend on the two indices, not on the proof that they differ. -/
theorem kpTransvectionPowerLift_congr {i j k l : Fin (s + 1)} (hij : i ≠ j) (hkl : k ≠ l)
    (hik : i = k) (hjl : j = l) (a : F) :
    kpTransvectionPowerLift σ hij a = kpTransvectionPowerLift σ hkl a := by
  subst hik hjl
  rfl

/-- Conjugating by the inverse of a lift of the simple reflection exchanges the upper
    and lower power lifts. -/
theorem inv_mul_kpTransvectionPowerLift_mul_of_simpleSwap {g : σ.Extension} {i : Fin s}
    (hg : projection σ g = permutation (s + 1) F (simpleSwap i)) (a : F) :
    g⁻¹ * kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) a * g =
      kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i).symm a := by
  have hg' : projection σ g⁻¹ = permutation (s + 1) F (simpleSwap i) := by
    rw [map_inv, hg, ← map_inv, simpleSwap, Equiv.swap_inv]
  have h := conj_kpTransvectionPowerLift_of_permutation σ hg' (simpleSwap_castSucc_ne_succ i) a
  rw [inv_inv] at h
  rw [h]
  apply kpTransvectionPowerLift_congr
  · exact Equiv.swap_apply_left _ _
  · exact Equiv.swap_apply_right _ _

/-- The simple reflection inverts exactly the simple root. -/
theorem isInversionRoot_simpleSwap_iff (i : Fin s) (p q : Fin (s + 1)) :
    IsInversionRoot (simpleSwap i) (p, q) ↔ p = i.castSucc ∧ q = i.succ := by
  have hv (k : Fin (s + 1)) : ((simpleSwap i)⁻¹ k).val =
      if k.val = i.val then i.val + 1 else if k.val = i.val + 1 then i.val else k.val := by
    rw [simpleSwap, Equiv.swap_inv, Equiv.swap_apply_def]
    have h1 : k = i.castSucc ↔ k.val = i.val := by rw [Fin.ext_iff, Fin.val_castSucc]
    have h2 : k = i.succ ↔ k.val = i.val + 1 := by rw [Fin.ext_iff, Fin.val_succ]
    by_cases ha : k.val = i.val
    · rw [ite_eq_left (h1.mpr ha), ite_eq_left ha, Fin.val_succ]
    · by_cases hb : k.val = i.val + 1
      · rw [ite_eq_right (mt h1.mp ha), ite_eq_left (h2.mpr hb), ite_eq_right ha, ite_eq_left hb, Fin.val_castSucc]
      · rw [ite_eq_right (mt h1.mp ha), ite_eq_right (mt h2.mp hb), ite_eq_right ha, ite_eq_right hb]
  simp only [IsInversionRoot, Fin.lt_def, hv, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  constructor
  · rintro ⟨h1, h2⟩
    split_ifs at h2 <;> omega
  · rintro ⟨h1, h2⟩
    refine ⟨by omega, ?_⟩
    split_ifs <;> omega

/-- The unique inversion root of a simple reflection. -/
def simpleInversionRoot (i : Fin s) : InversionRoot (simpleSwap i) :=
  ⟨(i.castSucc, i.succ), (isInversionRoot_simpleSwap_iff i _ _).mpr ⟨rfl, rfl⟩⟩

instance (i : Fin s) : Unique (InversionRoot (simpleSwap i)) where
  default := simpleInversionRoot i
  uniq r := by
    obtain ⟨⟨p, q⟩, h⟩ := r
    obtain ⟨rfl, rfl⟩ := (isInversionRoot_simpleSwap_iff i p q).mp h
    rfl

variable (hn : (n : F) ≠ 0)

include hn in
/-- The rank-one Gauss decomposition on the cover:
    `g⁻¹ ũ(t) = ũ(t⁻¹) γ_t ũ⁻(t⁻¹)`. -/
theorem inv_mul_kpTransvectionPowerLift_eq {g : σ.Extension} {i : Fin s}
    (hg : projection σ g = permutation (s + 1) F (simpleSwap i)) (t : Fˣ) :
    g⁻¹ * kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) (t : F) =
      kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) ((t : F)⁻¹) *
        kpSimpleResidueChangeLift σ g i t *
        kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i).symm ((t : F)⁻¹) := by
  have hab := simpleSwap_castSucc_ne_succ i
  have hγ := conj_kpTransvectionPowerLift_of_diagonal σ
    (projection_kpSimpleResidueChangeLift σ hn g i t hg) hab (-(t : F))
  have hval : (((if i.castSucc = i.castSucc then -t⁻¹ else if i.castSucc = i.succ then t else 1 : Fˣ)) : F) *
      (-(t : F)) * (((if i.succ = i.castSucc then -t⁻¹ else if i.succ = i.succ then t else 1 : Fˣ)⁻¹ : Fˣ) : F) =
        (t : F)⁻¹ := by
    rw [ite_eq_left rfl, ite_eq_right hab.symm, ite_eq_left rfl, Units.val_neg,
      Units.val_inv_eq_inv_val, neg_mul_neg, inv_mul_cancel₀ t.ne_zero, one_mul]
  rw [hval] at hγ
  let U := kpTransvectionPowerLift σ hab
  let L := kpTransvectionPowerLift σ hab.symm
  let γ := kpSimpleResidueChangeLift σ g i t
  have hγdef : γ = g⁻¹ * U t * L (-(t : F)⁻¹) * U t := rfl
  calc g⁻¹ * U t = (g⁻¹ * U t * L (-(t : F)⁻¹) * U t) * (U t)⁻¹ * (L (-(t : F)⁻¹))⁻¹ := by group
    _ = γ * U (-(t : F)) * L ((t : F)⁻¹) := by
      rw [← hγdef, inv_kpTransvectionPowerLift, inv_kpTransvectionPowerLift, neg_neg]
    _ = (γ * U (-(t : F)) * γ⁻¹) * γ * L ((t : F)⁻¹) := by group
    _ = U ((t : F)⁻¹) * γ * L ((t : F)⁻¹) := by rw [hγ]

end Simple

section Scaling

variable {F : Type u} [Field F] {s n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t u : Fin (s + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
  (hn : (n : F) ≠ 0)

/-- The Weyl pullback of a coordinate cocharacter under a transposition. -/
theorem kpDiagonalWeylPullback_swap_mulSingle {a b : Fin (s + 1)} (y : Fˣ) :
    kpDiagonalWeylPullback (Equiv.swap a b) (Pi.mulSingle a y) = Pi.mulSingle b y := by
  funext k
  simp only [kpDiagonalWeylPullback_apply, Pi.mulSingle_apply, Equiv.swap_apply_eq_iff,
    Equiv.swap_apply_left]

include hn in
/-- Scaling of the diagonal lift: `γ_{yⁿ t}` is `γ_t` multiplied by the central power
    section of the coroot of `(i + 1, i)` at `y`. -/
theorem kpSimpleResidueChangeLift_pow_mul {g : σ.Extension} {i : Fin s}
    (hg : projection σ g = permutation (s + 1) F (simpleSwap i)) (y t : Fˣ) :
    kpSimpleResidueChangeLift σ g i (y ^ n * t) =
      ((kpTorusPowerSection σ H c n hA hσ (kpRootDiagonal i.succ i.castSucc y)).val :
        σ.Extension) * kpSimpleResidueChangeLift σ g i t := by
  classical
  have hab := simpleSwap_castSucc_ne_succ i
  let a := i.castSucc
  let b := i.succ
  let E := kpTorusPowerSection σ H c n hA hσ (Pi.mulSingle a y)
  let e : σ.Extension := (E.val : σ.Extension)
  have he : projection σ e = diagonalUnits (Pi.mulSingle a y ^ n) := projection_sectionMap σ _
  have hya : ((Pi.mulSingle a y ^ n : Fin (s + 1) → Fˣ) a) = y ^ n := by
    rw [Pi.pow_apply, Pi.mulSingle_eq_same]
  have hyb : ((Pi.mulSingle a y ^ n : Fin (s + 1) → Fˣ) b) = 1 := by
    rw [Pi.pow_apply, Pi.mulSingle_eq_of_ne hab.symm, one_pow]
  let U := kpTransvectionPowerLift σ hab
  let L := kpTransvectionPowerLift σ hab.symm
  have hU : e * U t * e⁻¹ = U ((y ^ n * t : Fˣ) : F) := by
    have h := conj_kpTransvectionPowerLift_of_diagonal σ he hab (t : F)
    rw [hya, hyb, inv_one, Units.val_one, mul_one, ← Units.val_mul] at h
    exact h
  have hL : e * L (-(t : F)⁻¹) * e⁻¹ = L (-((y ^ n * t : Fˣ) : F)⁻¹) := by
    have h := conj_kpTransvectionPowerLift_of_diagonal σ he hab.symm (-(t : F)⁻¹)
    rw [hya, hyb, Units.val_one, one_mul] at h
    rw [h]
    congr 1
    rw [Units.val_mul, Units.val_inv_eq_inv_val, mul_inv]
    ring
  have hw : g⁻¹ * e * g = ((kpTorusPowerSection σ H c n hA hσ (Pi.mulSingle b y)).val :
      σ.Extension) := by
    have h := congrArg (fun φ => (((φ (Pi.mulSingle a y) :
      Subgroup.center (leviPreimage (BlockShape.singletons (s + 1)) σ)).val :
        leviPreimage (BlockShape.singletons (s + 1)) σ) : σ.Extension))
      (kpTorusPowerSection_weyl σ H c n hA hσ hg)
    have hpull : kpDiagonalWeylPullback (simpleSwap i) (Pi.mulSingle a y) = Pi.mulSingle b y :=
      kpDiagonalWeylPullback_swap_mulSingle y
    simp only [MonoidHom.comp_apply, hpull] at h
    exact h
  have hγ : kpSimpleResidueChangeLift σ g i t ∈ leviPreimage (BlockShape.singletons (s + 1)) σ :=
    (kpSimpleResidueTorusLift σ hn g i hg t).property
  have hcomm : kpSimpleResidueChangeLift σ g i t * e⁻¹ = e⁻¹ * kpSimpleResidueChangeLift σ g i t := by
    have h := Subgroup.mem_center_iff.mp (inv_mem E.property)
      ⟨kpSimpleResidueChangeLift σ g i t, hγ⟩
    exact congrArg Subtype.val h
  have hroot : ((kpTorusPowerSection σ H c n hA hσ (kpRootDiagonal b a y)).val : σ.Extension) =
      ((kpTorusPowerSection σ H c n hA hσ (Pi.mulSingle b y)).val : σ.Extension) * e⁻¹ := by
    change ((kpTorusPowerSection σ H c n hA hσ (Pi.mulSingle b y * (Pi.mulSingle a y)⁻¹)).val :
      σ.Extension) = _
    rw [map_mul, map_inv]
    rfl
  have hdef (x : Fˣ) : kpSimpleResidueChangeLift σ g i x =
      g⁻¹ * U (x : F) * L (-(x : F)⁻¹) * U (x : F) := rfl
  rw [hroot, hdef, hdef, ← hU, ← hL, ← hw]
  calc g⁻¹ * (e * U t * e⁻¹) * (e * L (-(t : F)⁻¹) * e⁻¹) * (e * U t * e⁻¹)
      = g⁻¹ * e * g * ((g⁻¹ * U t * L (-(t : F)⁻¹) * U t) * e⁻¹) := by group
    _ = g⁻¹ * e * g * e⁻¹ * (g⁻¹ * U t * L (-(t : F)⁻¹) * U t) := by
      rw [← hdef, hcomm]
      group

end Scaling

section LocalSimple

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {s n : ℕ} (σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F))
  (hn : (n : F) ≠ 0)

/-- The canonical lift with given inversion coordinate for a simple reflection is the
    upper power lift with that parameter. -/
theorem kpInversionLift_simpleSwap (i : Fin s) (X : InversionRoot (simpleSwap i) → F) :
    kpInversionLift σ hn (simpleSwap i) X =
      kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) (X (simpleInversionRoot i)) := by
  rw [kpTransvectionPowerLift_eq_kpUpperUnipotentLift σ hn Fin.castSucc_lt_succ, kpInversionLift]
  congr 1
  apply Subtype.ext
  apply Units.ext
  ext p q
  change ((inversionCoordinates (simpleSwap i)).symm X).val p q =
    Matrix.transvection i.castSucc i.succ (X (simpleInversionRoot i)) p q
  rw [GeneralLinear.inversionCoordinates_symm_entry, Matrix.transvection, Matrix.add_apply,
    Matrix.one_apply, Matrix.single_apply]
  by_cases h : p = i.castSucc ∧ q = i.succ
  · obtain ⟨rfl, rfl⟩ := h
    rw [dite_eq_left ((isInversionRoot_simpleSwap_iff i _ _).mpr ⟨rfl, rfl⟩),
      ite_eq_right (simpleSwap_castSucc_ne_succ i), ite_eq_left ⟨rfl, rfl⟩, zero_add]
    rfl
  · rw [dite_eq_right (mt (isInversionRoot_simpleSwap_iff i p q).mp h),
      ite_eq_right (show ¬(i.castSucc = p ∧ i.succ = q) from fun h' => h ⟨h'.1.symm, h'.2.symm⟩),
      add_zero]


variable (D : LocalSplitData (projection σ))

/-- Power lifts of positive roots lie in the lifted upper unipotent group. -/
theorem kpTransvectionPowerLift_mem_kpWhittakerSubgroup {i j : Fin (s + 1)} (hij : i < j)
    (a : F) : kpTransvectionPowerLift σ hij.ne a ∈ kpWhittakerSubgroup σ D hn := by
  rw [kpTransvectionPowerLift_eq_kpUpperUnipotentLift σ hn hij]
  exact kpUpperUnipotentLift_mem σ D hn _

include hn in
/-- The upper power lift of the simple root is continuous in its parameter. -/
theorem continuous_kpTransvectionPowerLift_simple (i : Fin s) :
    letI := D.topology
    Continuous (kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i)) := by
  let _ : TopologicalSpace σ.Extension := D.topology
  have h : kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) =
      kpInversionLift σ hn (simpleSwap i) ∘ (fun a : F => fun _ => a) := by
    funext a
    rw [Function.comp_apply, kpInversionLift_simpleSwap]
  rw [h]
  exact (continuous_kpInversionLift D hn (simpleSwap i)).comp
    (continuous_pi fun _ => continuous_id)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem kpRootDiagonal_comp_simpleSwap (i : Fin s) (y : Fˣ) :
    kpRootDiagonal (F := F) i.castSucc i.succ y ∘ (simpleSwap i : Fin (s + 1) → Fin (s + 1)) =
      (kpRootDiagonal i.castSucc i.succ y)⁻¹ := by
  have hab := simpleSwap_castSucc_ne_succ i
  funext k
  rw [Function.comp_apply, Pi.inv_apply, kpRootDiagonal_apply hab, kpRootDiagonal_apply hab,
    simpleSwap, Equiv.swap_apply_def]
  by_cases ha : k = i.castSucc
  · subst k
    simp [hab.symm]
  · by_cases hb : k = i.succ
    · subst k
      simp [ha]
    · simp [ha, hb]

/-- The root product of the upper unipotent group on the simple coroot at `y` is `|y|²`. -/
theorem upperRootProduct_one_kpRootDiagonal (i : Fin s) (y : Fˣ) :
    GeneralLinear.upperRootProduct F 1 (kpRootDiagonal i.castSucc i.succ y) =
      (LocalFieldData.ofInstances F).normalizedAbsUnits y ^ 2 := by
  classical
  have hab := simpleSwap_castSucc_ne_succ i
  set t := kpRootDiagonal (F := F) i.castSucc i.succ y
  have hw : GeneralLinear.upperRootProduct F (simpleSwap i) t = 1 := by
    have h := GeneralLinear.upperRootProduct_one_mul_comp F (simpleSwap i) t
    rw [kpRootDiagonal_comp_simpleSwap, GeneralLinear.upperRootProduct_inv, mul_inv_cancel] at h
    apply Units.ext
    have h' := congrArg (fun u : ℝ≥0ˣ => (u : ℝ≥0)) h
    simp only [Units.val_one, Units.val_pow_eq_pow_val] at h'
    have h2 : ((GeneralLinear.upperRootProduct F (simpleSwap i) t : ℝ≥0)) ^ 2 = 1 ^ 2 := by
      rw [← h', one_pow]
    exact (pow_left_inj₀ zero_le zero_le_one two_ne_zero).mp h2
  rw [upperRootProduct_one_eq_mul (simpleSwap i) t, hw, one_mul, Fintype.prod_unique]
  have h1 : t i.castSucc = y := by
    change kpRootDiagonal (F := F) i.castSucc i.succ y i.castSucc = y
    rw [kpRootDiagonal_apply hab, ite_eq_left rfl]
  have h2 : t i.succ = y⁻¹ := by
    change kpRootDiagonal (F := F) i.castSucc i.succ y i.succ = y⁻¹
    rw [kpRootDiagonal_apply hab, ite_eq_right hab.symm, ite_eq_left rfl]
  change (LocalFieldData.ofInstances F).normalizedAbsUnits (t i.castSucc) /
    (LocalFieldData.ofInstances F).normalizedAbsUnits (t i.succ) = _
  rw [h1, h2, map_inv, div_inv_eq_mul, sq]

/-- The Haar modulus of the lifted upper unipotent group at a lift of the simple coroot
    at `y` is `|y|²`. -/
theorem kpTorusModulus_of_kpRootDiagonal {i : Fin s}
    (l : leviPreimage (BlockShape.singletons (s + 1)) σ) (y : Fˣ)
    (hl : projection σ l.val = diagonalUnits (kpRootDiagonal i.castSucc i.succ y)) :
    (kpTorusModulus σ D hn l : ℝ≥0) =
      ((LocalFieldData.ofInstances F).normalizedAbsUnits y : ℝ≥0) ^ 2 := by
  have ht : ((projection σ l.val : GeneralLinear (s + 1) F) :
      Matrix (Fin (s + 1)) (Fin (s + 1)) F) =
        Matrix.diagonal fun k => ((kpRootDiagonal i.castSucc i.succ y k : Fˣ) : F) := by
    rw [hl, GeneralLinear.Iwasawa.diagonalUnits_val]
  rw [kpTorusModulus_eq hn l _ ht, upperRootProduct_one_kpRootDiagonal, Units.val_pow_eq_pow_val]

end LocalSimple

end Langlands.KazhdanPatterson
