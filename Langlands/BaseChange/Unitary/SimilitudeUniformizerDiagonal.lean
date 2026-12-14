import Langlands.BaseChange.Unitary.SimilitudeCyclicValuations
import Langlands.BaseChange.Unitary.SimilitudeLeviProductCoefficientValuation
import Langlands.BaseChange.Unitary.SimilitudeComponentSource
import Langlands.BaseChange.Unitary.SimilitudeBorelParameter
import Langlands.BaseChange.Unitary.SimilitudeRegularElementaryTest

/-! # Diagonal representatives by powers of a common uniformizer -/

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

open PrincipalSeries

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

/-- A scalar unit of order one at every coefficient index. -/
def IsCommonUniformizer (π : Sˣ) : Prop :=
  ∀ w, (C.unitary.localData w).ord (C.scalar π w) = 1

/-- Diagonal entries that are integral powers of a single scalar unit. -/
def IsPowerDiagonal (π : Sˣ) (t : C.T) : Prop :=
  ∀ w i, ∃ k : ℤ, C.linearMatrix t.val i i w = C.scalar ((π ^ k : Sˣ) : S) w

theorem ord_lt_iff_valuation_gt {K : Type*} [Field K] [TopologicalSpace K]
    [ValuativeRel K] [IsNonarchimedeanLocalField K] {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    (LocalFieldData.ofInstances K).ord x < (LocalFieldData.ofInstances K).ord y ↔
      ValuativeRel.valuation K y < ValuativeRel.valuation K x := by
  let T := LocalFieldData.ofInstances K
  have h : T.discreteValuation y < T.discreteValuation x ↔
      ValuativeRel.valuation K y < ValuativeRel.valuation K x :=
    map_lt_map_iff (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K)
  rw [← h, ← WithZero.log_lt_log ((map_ne_zero _).mpr hy) ((map_ne_zero _).mpr hx)]
  exact neg_lt_neg_iff

private theorem ord_strict_map {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L]
    [TopologicalSpace K] [ValuativeRel K] [IsNonarchimedeanLocalField K]
    [TopologicalSpace L] [ValuativeRel L] [IsNonarchimedeanLocalField L]
    (f : K →+* L) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : (LocalFieldData.ofInstances K).ord x < (LocalFieldData.ofInstances K).ord y) :
    (LocalFieldData.ofInstances L).ord (f x) < (LocalFieldData.ofInstances L).ord (f y) := by
  have hfx := (map_ne_zero_iff f f.injective).mpr hx
  rw [ord_lt_iff_valuation_gt hx hy] at h
  rw [ord_lt_iff_valuation_gt hfx ((map_ne_zero_iff f f.injective).mpr hy)]
  have he : ValuativeRel.valuation K (y / x) < 1 := by
    rw [map_div₀, div_lt_one₀ (lt_of_le_of_lt zero_le h)]
    exact h
  have hm := LocalFieldRingHom.valuation_map_lt_one f he
  rwa [map_div₀, map_div₀, div_lt_one₀ (pos_of_ne_zero ((map_ne_zero _).mpr hfx))] at hm

end SimilitudeModel

namespace UnramifiedSimilitudeDatum

open SimilitudeModel

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (D : UnramifiedSimilitudeDatum F n)

theorem commonUniformizers {π : Fˣ} (hπ : (LocalFieldData.ofInstances F).ord (π : F) = 1) :
    D.base.IsCommonUniformizer π ∧
      D.upper.IsCommonUniformizer (Units.map (algebraMap F D.extension.L) π) := by
  have hu : D.upper.IsCommonUniformizer (Units.map (algebraMap F D.extension.L) π) := by
    intro w
    change -WithZero.log ((D.upper.unitary.localData w).discreteValuation
      (D.upper.scalar (algebraMap F D.extension.L π) w)) = 1
    rw [D.discreteValuation_upperScalar]
    exact hπ
  refine ⟨?_, hu⟩
  intro v
  obtain ⟨w, rfl⟩ := D.componentSource_surjective v
  let f := (Pi.evalRingHom _ (D.componentSource w)).comp D.base.scalar
  have hf : f π ≠ 0 := (map_ne_zero_iff f f.injective).mpr π.ne_zero
  have hp := ord_strict_map f one_ne_zero π.ne_zero (by rw [LocalFieldData.ord_one, hπ]; decide)
  rw [map_one, LocalFieldData.ord_one] at hp
  let T := D.base.unitary.localData (D.componentSource w)
  change 0 < T.ord (f π) at hp
  change T.ord (f π) = 1
  by_contra hn
  obtain ⟨x, hx, hx1⟩ := T.ord_surjective_nonzero 1
  have ha := ord_strict_map (D.componentExtend w) one_ne_zero hx
    (show T.ord 1 < T.ord x by rw [T.ord_one, hx1]; decide)
  have hb := ord_strict_map (D.componentExtend w) hx hf (show T.ord x < T.ord (f π) by omega)
  have he : D.componentExtend w (f π) = D.upper.scalar (algebraMap F D.extension.L π) w :=
    (D.coefficientExtend_apply (D.base.scalar π) w).symm.trans
      (congrFun (D.coefficientExtend_scalar π) w)
  rw [map_one, LocalFieldData.ord_one] at ha
  rw [he] at hb
  have hc : (LocalFieldData.ofInstances (D.upper.unitary.B w)).ord
      (D.upper.scalar (algebraMap F D.extension.L π) w) = 1 := hu w
  omega

end UnramifiedSimilitudeDatum

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)
  {π : Sˣ}

theorem ord_scalar_power (hπ : C.IsCommonUniformizer π) (w : C.unitary.W) (k : ℤ) :
    (C.unitary.localData w).ord (C.scalar ((π ^ k : Sˣ) : S) w) = k := by
  let f := (Pi.evalRingHom _ w).comp C.scalar
  change (C.unitary.localData w).ord ((Units.map f.toMonoidHom (π ^ k) : (C.unitary.B w)ˣ) :
    C.unitary.B w) = k
  rw [map_zpow, Units.val_zpow_eq_zpow_val, LocalFieldData.ord_zpow]
  exact (congrArg (k * ·) (hπ w)).trans (mul_one k)

private noncomputable def powerEntries (π : Sˣ) (t : C.T) (i : Fin n) : C.Mˣ :=
  MulEquiv.piUnits.symm fun w => Units.map ((Pi.evalRingHom _ w).comp C.scalar).toMonoidHom
    (π ^ C.diagonalOrd t w i)

private theorem powerEntries_mul (π : Sˣ) (t : C.T) (i : Fin n) (w : C.unitary.W) :
    ((C.powerEntries π t i : C.M) * C.unitary.coefficientConjugation
      (C.powerEntries π t i.rev : C.M)) w =
      C.scalar ((π ^ (C.unitary.localData w).ord (C.scalar (C.multiplier t.val) w) : Sˣ) : S) w := by
  let b := C.diagonalOrd t (C.unitary.bar w) i.rev
  have he := congrFun (C.coefficientConjugation_scalar ((π ^ b : Sˣ) : S)) w
  change C.scalar ((π ^ C.diagonalOrd t w i : Sˣ) : S) w *
    C.unitary.coefficientConjugation (C.scalar ((π ^ b : Sˣ) : S)) w = _
  rw [he, ← C.diagonalOrd_add_diagonalOrd_bar_rev t w i, zpow_add, Units.val_mul, map_mul,
    Pi.mul_apply]

variable [NeZero n]

/-- Taking just the powers indicated by the orders of the entries still gives a
similitude. The products at paired positions are independent of the position. -/
theorem exists_powerDiagonal (π : Sˣ) (t : C.T) :
    ∃ u : C.T, ∀ w i, C.linearMatrix u.val i i w =
      C.scalar ((π ^ C.diagonalOrd t w i : Sˣ) : S) w := by
  let d := C.powerEntries π t
  let a := d 0 * (Units.map C.unitary.coefficientConjugation.toMonoidHom (d (0 : Fin n).rev))
  have he (i : Fin n) : (d i : C.M) * C.unitary.coefficientConjugation (d i.rev : C.M) = a := by
    funext w
    exact (C.powerEntries_mul π t i w).trans (C.powerEntries_mul π t 0 w).symm
  have ha : C.unitary.coefficientConjugation a = a := by
    change C.unitary.coefficientConjugation ((d 0 : C.M) *
      C.unitary.coefficientConjugation (d (0 : Fin n).rev : C.M)) = a
    rw [map_mul, C.coefficientConjugation_involutive, mul_comm]
    simpa only [Fin.rev_rev] using he (0 : Fin n).rev
  obtain ⟨s, hs⟩ := (C.fixedCoefficients _).mp ha
  have hb : C.unitary.coefficientConjugation (a⁻¹ : C.Mˣ) = (a⁻¹ : C.Mˣ) := by
    exact congrArg (fun u : C.Mˣ => ((u⁻¹ : C.Mˣ) : C.M))
      (show Units.map C.unitary.coefficientConjugation.toMonoidHom a = a from Units.ext ha) |>.trans
        rfl
  obtain ⟨r, hr⟩ := (C.fixedCoefficients _).mp hb
  have hsr : s * r = 1 := C.scalar_closedEmbedding.injective (by rw [map_mul, hs, hr, a.mul_inv, map_one])
  let m : Sˣ := ⟨s, r, hsr, (mul_comm r s).trans hsr⟩
  have hd (i : Fin n) : (d i : C.M) * C.unitary.coefficientConjugation (d i.rev : C.M) =
      C.scalar (m : S) := (he i).trans hs.symm
  refine ⟨C.ofTorusDiagonal d m hd, fun w i => ?_⟩
  change (C.torusDiagonal (C.ofTorusDiagonal d m hd) i : C.M) w = _
  rw [C.torusDiagonal_ofTorusDiagonal]
  rfl

noncomputable def powerDiagonal (π : Sˣ) (t : C.T) : C.T := (C.exists_powerDiagonal π t).choose

theorem powerDiagonal_apply (π : Sˣ) (t : C.T) (w : C.unitary.W) (i : Fin n) :
    C.linearMatrix (C.powerDiagonal π t).val i i w =
      C.scalar ((π ^ C.diagonalOrd t w i : Sˣ) : S) w :=
  (C.exists_powerDiagonal π t).choose_spec w i

theorem diagonalOrd_powerDiagonal (hπ : C.IsCommonUniformizer π) (t : C.T) :
    C.diagonalOrd (C.powerDiagonal π t) = C.diagonalOrd t := by
  funext w i
  change (C.unitary.localData w).ord (C.linearMatrix (C.powerDiagonal π t).val i i w) = _
  rw [C.powerDiagonal_apply, C.ord_scalar_power hπ]

variable [IsTopologicalRing S] [T2Space S]

theorem sameTorusCoset_powerDiagonal (hπ : C.IsCommonUniformizer π) (t : C.T) :
    SameTorusCoset C.principalSeriesBorel t (C.powerDiagonal π t) := by
  apply (C.mem_K_iff_diagonalOrd (t⁻¹ * C.powerDiagonal π t)).mpr
  intro w i
  rw [C.diagonalOrd_mul_apply, C.diagonalOrd_inv_apply, C.diagonalOrd_powerDiagonal hπ, neg_add_cancel]

theorem powerDiagonal_unique (hπ : C.IsCommonUniformizer π) {t u : C.T}
    (hu : C.IsPowerDiagonal π u) (ho : C.diagonalOrd u = C.diagonalOrd t) :
    u = C.powerDiagonal π t := by
  apply Subtype.ext
  apply C.matrixUnit_injective
  rw [← C.diagonalUnits_torusDiagonal u, ← C.diagonalUnits_torusDiagonal (C.powerDiagonal π t)]
  apply congrArg C.diagonalUnits
  funext i
  apply Units.ext
  funext w
  obtain ⟨k, hk⟩ := hu w i
  have he : C.diagonalOrd u w i = k := by
    change (C.unitary.localData w).ord (C.linearMatrix u.val i i w) = _
    rw [hk, C.ord_scalar_power hπ]
  change C.linearMatrix u.val i i w = C.linearMatrix (C.powerDiagonal π t).val i i w
  rw [hk, C.powerDiagonal_apply, ← ho, he]

end SimilitudeModel

end Langlands.BaseChange.Unitary
