import Langlands.BaseChange.Unitary.SimilitudeCartan
import Langlands.BaseChange.Unitary.UnramifiedQuadraticNorm
import Langlands.BaseChange.Unitary.SimilitudeMultiplierImage
import Langlands.BaseChange.Unitary.SimilitudeChartGroup

/-! # Central points of the hyperspecial level with a prescribed multiplier

See `SimilitudeLevelCenter.md`.
-/

noncomputable section

set_option autoImplicit false

open Langlands.Shimura

namespace Langlands.BaseChange.Unitary

section Abstract

variable {P A : Type*} [Group P] [CommGroup A] (ν : P →* A) (Cs : Subgroup A) (K T : Subgroup P)

/-- Double cosets through a point of `ν⁻¹(Cs)` restrict to double cosets of the level of
`ν⁻¹(Cs)` when every multiplier of the level is the multiplier of a central point of it. -/
theorem ambientDoubleCosetRestricts_of_central
    (h : ∀ k ∈ K, ∃ z ∈ K, (∀ g, z * g = g * z) ∧ ν z = ν k) :
    AmbientDoubleCosetRestricts (Cs.comap ν) K := by
  intro x
  ext y
  rw [Set.mem_preimage, DoubleCoset.mem_doubleCoset, DoubleCoset.mem_doubleCoset]
  constructor
  · rintro ⟨a, ha, b, hb, hy⟩
    have hy' : y.val = a * x.val * b := hy
    obtain ⟨z, hz, hcomm, hzb⟩ := h b hb
    have hb' : z⁻¹ * b ∈ Cs.comap ν := by
      rw [Subgroup.mem_comap, map_mul, map_inv, hzb, inv_mul_cancel]
      exact one_mem _
    have hyx : y.val = (a * z) * x.val * (z⁻¹ * b) := by
      rw [hy']
      calc a * x.val * b = a * (x.val * z) * (z⁻¹ * b) := by group
        _ = a * (z * x.val) * (z⁻¹ * b) := by rw [hcomm x.val]
        _ = (a * z) * x.val * (z⁻¹ * b) := by group
    have ha' : a * z ∈ Cs.comap ν := by
      have he : a * z = y.val * (z⁻¹ * b)⁻¹ * x.val⁻¹ := by
        rw [hyx]
        group
      rw [he]
      exact mul_mem (mul_mem y.property (inv_mem hb')) (inv_mem x.property)
    exact ⟨⟨a * z, ha'⟩, Subgroup.mem_subgroupOf.mpr (mul_mem ha hz), ⟨z⁻¹ * b, hb'⟩,
      Subgroup.mem_subgroupOf.mpr (mul_mem (inv_mem hz) hb), Subtype.ext hyx⟩
  · rintro ⟨a, ha, b, hb, hy⟩
    exact ⟨a.val, ha, b.val, hb, congrArg Subtype.val hy⟩

/-- A double coset decomposition through `T` gives one through `T ∩ ν⁻¹(Cs)` for points of
`ν⁻¹(Cs)`, when every multiplier of the level is that of a central point of `K ∩ T`. -/
theorem exists_torus_doubleCoset_of_central
    (hcartan : ∀ x : P, ∃ t ∈ T, x ∈ DoubleCoset.doubleCoset t (K : Set P) K)
    (h : ∀ k ∈ K, ∃ z ∈ K, z ∈ T ∧ (∀ g, z * g = g * z) ∧ ν z = ν k)
    (x : P) (hx : x ∈ Cs.comap ν) :
    ∃ t ∈ T, t ∈ Cs.comap ν ∧ x ∈ DoubleCoset.doubleCoset t (K : Set P) K := by
  obtain ⟨t, ht, hxt⟩ := hcartan x
  obtain ⟨a, ha, b, hb, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hxt
  obtain ⟨z, hzK, hzT, -, hz⟩ := h (a * b) (mul_mem ha hb)
  have hmem : z * t ∈ Cs.comap ν := by
    have he : ν (z * t) = ν (a * t * b) := by
      simp only [map_mul, hz]
      exact mul_right_comm _ _ _
    rw [Subgroup.mem_comap, he]
    exact hx
  refine ⟨z * t, mul_mem hzT ht, hmem, DoubleCoset.mem_doubleCoset.mpr
    ⟨a * z⁻¹, mul_mem ha (inv_mem hzK), b, hb, by group⟩⟩

end Abstract

theorem valuation_eq_one_of_mul_eq_one {B : Type*} [Field B] [ValuativeRel B] {a b : B}
    (hab : a * b = 1) (ha : ValuativeRel.valuation B a ≤ 1)
    (hb : ValuativeRel.valuation B b ≤ 1) : ValuativeRel.valuation B a = 1 := by
  refine le_antisymm ha ?_
  have h : ValuativeRel.valuation B a * ValuativeRel.valuation B b ≤
      ValuativeRel.valuation B a * 1 := by gcongr
  rwa [← map_mul, hab, map_one, mul_one] at h

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

/-- The coefficient of the multiplier at an index is a diagonal entry of `g g*`. -/
theorem scalar_multiplier_eq_sum [NeZero n] (g : C.G) (w : C.unitary.W) :
    C.scalar (C.multiplier g : S) w =
      ∑ k, (C.matrixUnit g).val w 0 k * C.adjoint (C.matrixUnit g).val w k 0 := by
  have h := congrArg (fun X => X 0 0) (C.matrixUnit_mul_adjoint_at g w)
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one] at h
  exact h.symm

theorem valuation_scalar_multiplier_le_one [NeZero n] {g : C.G}
    (hg : (C.matrixUnit g).val ∈ C.unitary.order) (w : C.unitary.W) :
    ValuativeRel.valuation (C.unitary.B w) (C.scalar (C.multiplier g : S) w) ≤ 1 := by
  have hadj : C.adjoint (C.matrixUnit g).val ∈ C.unitary.order :=
    C.unitary.involution_mem_order hg
  rw [C.scalar_multiplier_eq_sum, ← Valuation.mem_integer_iff]
  exact sum_mem fun k _ => mul_mem (hg w 0 k) (hadj w k 0)

/-- At a fixed index, an element of valuation one fixed by the conjugation is the norm of an
element of valuation one. -/
theorem exists_unit_mul_fixedConj {w : C.unitary.W} (h : C.unitary.bar w = w)
    {x : C.unitary.B w} (hx : C.unitary.fixedConj w h x = x)
    (hv : ValuativeRel.valuation (C.unitary.B w) x = 1) :
    ∃ y : (C.unitary.B w)ˣ, (y : C.unitary.B w) * C.unitary.fixedConj w h y = x ∧
      ValuativeRel.valuation (C.unitary.B w) y = 1 := by
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hv
    exact zero_ne_one hv
  have hd : (LocalFieldData.ofInstances (C.unitary.B w)).discreteValuation x = 1 := by
    change Langlands.FML.normalizedMultiplicativeValuation (C.unitary.B w) x = 1
    rw [Langlands.FML.normalizedMultiplicativeValuation, Valuation.map_apply, hv, map_one]
  have hord : Even ((LocalFieldData.ofInstances (C.unitary.B w)).ord x) := by
    simp [LocalFieldData.ord, hd]
  obtain ⟨y, hy⟩ := (exists_mul_conj_eq_iff_even_ord (C.unitary.fixedConj w h)
    (C.unitary.continuous_fixedConj w h) (C.unitary.continuous_fixedConj_symm w h)
    (C.unitary.unramified w h) hx hx0).mpr hord
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hy
    exact hx0 hy.symm
  refine ⟨Units.mk0 y hy0, hy, ?_⟩
  change ValuativeRel.valuation (C.unitary.B w) y = 1
  have hmap := Langlands.LocalField.valuation_le_one_map_iff (C.unitary.fixedConj w h)
    (C.unitary.continuous_fixedConj w h) (C.unitary.continuous_fixedConj_symm w h) y
  have hprod : ValuativeRel.valuation (C.unitary.B w) y *
      ValuativeRel.valuation (C.unitary.B w) (C.unitary.fixedConj w h y) = 1 := by
    rw [← map_mul, hy, hv]
  by_cases hle : ValuativeRel.valuation (C.unitary.B w) y ≤ 1
  · exact le_antisymm hle (by
      have h1 : ValuativeRel.valuation (C.unitary.B w) y *
          ValuativeRel.valuation (C.unitary.B w) (C.unitary.fixedConj w h y) ≤
          ValuativeRel.valuation (C.unitary.B w) y * 1 := by gcongr; exact hmap.mpr hle
      rwa [hprod, mul_one] at h1)
  · exfalso
    have hlt : 1 < ValuativeRel.valuation (C.unitary.B w) y := lt_of_not_ge hle
    have hc : 1 ≤ ValuativeRel.valuation (C.unitary.B w) (C.unitary.fixedConj w h y) :=
      le_of_lt (lt_of_not_ge fun h' => hle (hmap.mp h'))
    have h1 : ValuativeRel.valuation (C.unitary.B w) y * 1 ≤
        ValuativeRel.valuation (C.unitary.B w) y *
          ValuativeRel.valuation (C.unitary.B w) (C.unitary.fixedConj w h y) := by gcongr
    rw [hprod, mul_one] at h1
    exact absurd h1 (not_le.mpr hlt)

/-- A multiplier whose scalar has valuation one at every index is the norm of a coefficient
of valuation one at every index. -/
theorem exists_integral_norm (t : Sˣ)
    (ht : ∀ w, ValuativeRel.valuation (C.unitary.B w) (C.scalar t w) = 1) :
    ∃ m : C.Mˣ, (m : C.M) * C.unitary.coefficientConjugation m = C.scalar t ∧
      ∀ w, ValuativeRel.valuation (C.unitary.B w) ((m : C.M) w) = 1 := by
  classical
  have hy : ∀ (w : C.unitary.W) (h : C.unitary.bar w = w), ∃ y : (C.unitary.B w)ˣ,
      (y : C.unitary.B w) * C.unitary.fixedConj w h y = C.scalar t w ∧
        ValuativeRel.valuation (C.unitary.B w) y = 1 :=
    fun w h => C.exists_unit_mul_fixedConj h (C.fixedConj_scalar w h t) (ht w)
  choose y hy hyv using hy
  let _ : LinearOrder C.unitary.W :=
    LinearOrder.lift' (Finite.equivFin C.unitary.W) (Finite.equivFin C.unitary.W).injective
  let u : C.Mˣ := Units.map C.scalar.toMonoidHom t
  let e : ∀ w, (C.unitary.B w)ˣ := fun w =>
    if h : C.unitary.bar w = w then y w h
    else if w < C.unitary.bar w then Units.map (Pi.evalMonoidHom C.unitary.B w) u else 1
  refine ⟨MulEquiv.piUnits.symm e, ?_, ?_⟩
  · have he : ∀ w, ((MulEquiv.piUnits.symm e : C.Mˣ) : C.M) w = (e w : C.unitary.B w) :=
      fun _ => rfl
    funext w
    change ((MulEquiv.piUnits.symm e : C.Mˣ) : C.M) w * C.unitary.c w
      (((MulEquiv.piUnits.symm e : C.Mˣ) : C.M) (C.unitary.bar w)) = C.scalar t w
    have hbb : C.unitary.bar (C.unitary.bar w) = w := C.unitary.bar_involutive w
    by_cases h : C.unitary.bar w = w
    · rw [← ringEquiv_cast_pi_apply (R := C.unitary.B)
        ((MulEquiv.piUnits.symm e : C.Mˣ) : C.M) h.symm, he]
      simp only [e, dite_eq_left h]
      exact hy w h
    · have h' : ¬ C.unitary.bar (C.unitary.bar w) = C.unitary.bar w := by
        rw [hbb]; exact Ne.symm h
      rw [he, he]
      by_cases hw : w < C.unitary.bar w
      · have h1 : ¬ C.unitary.bar w < C.unitary.bar (C.unitary.bar w) := by
          rw [hbb]; exact lt_asymm hw
        simp only [e, dite_eq_right h, dite_eq_right h', ite_eq_left hw, ite_eq_right h1,
          Units.val_one, map_one, mul_one]
        rfl
      · have h1 : C.unitary.bar w < C.unitary.bar (C.unitary.bar w) := by
          rw [hbb]
          exact lt_of_le_of_ne (not_lt.mp hw) h
        simp only [e, dite_eq_right h, dite_eq_right h', ite_eq_right hw, ite_eq_left h1,
          Units.val_one, one_mul]
        exact congrFun (C.coefficientConjugation_scalar t) w
  · intro w
    change ValuativeRel.valuation (C.unitary.B w) (e w : C.unitary.B w) = 1
    by_cases h : C.unitary.bar w = w
    · simp only [e, dite_eq_left h]
      exact hyv w h
    · by_cases hw : w < C.unitary.bar w
      · simp only [e, dite_eq_right h, ite_eq_left hw]
        exact ht w
      · simp only [e, dite_eq_right h, ite_eq_right hw, Units.val_one, map_one]

/-- The scalar similitude with coefficient `m` and multiplier `t`. -/
def scalarPoint (t : Sˣ) (m : C.Mˣ)
    (hm : (m : C.M) * C.unitary.coefficientConjugation m = C.scalar t) : C.G :=
  ⟨(C.diagonalUnits fun _ => m, t), C.diagonalUnits_mem_similitudes t _ fun _ => hm⟩

@[simp] theorem multiplier_scalarPoint (t : Sˣ) (m : C.Mˣ)
    (hm : (m : C.M) * C.unitary.coefficientConjugation m = C.scalar t) :
    C.multiplier (C.scalarPoint t m hm) = t := rfl

theorem matrixUnit_scalarPoint_apply (t : Sˣ) (m : C.Mˣ)
    (hm : (m : C.M) * C.unitary.coefficientConjugation m = C.scalar t) (w : C.unitary.W) :
    (C.matrixUnit (C.scalarPoint t m hm)).val w = Matrix.diagonal fun _ => (m : C.M) w :=
  C.diagonalUnits_apply _ w

variable [IsTopologicalRing S] [T2Space S] [NeZero n]

theorem scalarPoint_commute (t : Sˣ) (m : C.Mˣ)
    (hm : (m : C.M) * C.unitary.coefficientConjugation m = C.scalar t) (g : C.G) :
    C.scalarPoint t m hm * g = g * C.scalarPoint t m hm := by
  apply C.matrixUnit_injective
  rw [map_mul, map_mul]
  apply Units.ext
  funext w
  simp only [Units.val_mul, Pi.mul_apply, C.matrixUnit_scalarPoint_apply]
  rw [← Matrix.scalar_apply]
  exact Matrix.scalar_commute _ (fun _ => Commute.all _ _) _

omit [IsTopologicalRing S] [T2Space S] [NeZero n] in
theorem scalarPoint_mem_T (t : Sˣ) (m : C.Mˣ)
    (hm : (m : C.M) * C.unitary.coefficientConjugation m = C.scalar t) :
    C.scalarPoint t m hm ∈ C.T := by
  rw [C.mem_T_iff]
  intro i j hij
  funext w
  change (C.matrixUnit (C.scalarPoint t m hm)).val w i j = 0
  rw [C.matrixUnit_scalarPoint_apply, Matrix.diagonal_apply_ne _ hij]

theorem scalarPoint_mem_K (t : Sˣ) (m : C.Mˣ)
    (hm : (m : C.M) * C.unitary.coefficientConjugation m = C.scalar t)
    (hv : ∀ w, ValuativeRel.valuation (C.unitary.B w) ((m : C.M) w) = 1) :
    C.scalarPoint t m hm ∈ C.K.subgroup := by
  have hdiag (d : C.Mˣ) (hd : ∀ w, ValuativeRel.valuation (C.unitary.B w) ((d : C.M) w) ≤ 1) :
      (C.diagonalUnits fun _ => d : C.unitary.R) ∈ C.unitary.order := by
    intro w i j
    rw [C.diagonalUnits_apply]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq]
      exact (Valuation.mem_integer_iff _ _).mpr (hd w)
    · rw [Matrix.diagonal_apply_ne _ hij]
      exact zero_mem _
  have hinv : ∀ w, ValuativeRel.valuation (C.unitary.B w) (((m⁻¹ : C.Mˣ) : C.M) w) ≤ 1 := by
    intro w
    have he : ((m⁻¹ : C.Mˣ) : C.M) w = ((m : C.M) w)⁻¹ := by
      exact eq_inv_of_mul_eq_one_left (congrFun (Units.inv_mul m) w)
    rw [he, map_inv₀, hv w, inv_one]
  refine ⟨hdiag m fun w => (hv w).le, ?_⟩
  change ((C.diagonalUnits fun _ => m)⁻¹ : C.H).val ∈ C.unitary.order
  rw [← map_inv]
  exact hdiag m⁻¹ hinv

/-- Every multiplier of valuation one at every index is the multiplier of a central diagonal
point of the hyperspecial level. -/
theorem exists_central_of_valuation_eq_one (t : Sˣ)
    (ht : ∀ w, ValuativeRel.valuation (C.unitary.B w) (C.scalar t w) = 1) :
    ∃ z ∈ C.K.subgroup, z ∈ C.T ∧ (∀ g, z * g = g * z) ∧ C.multiplier z = t := by
  obtain ⟨m, hm, hv⟩ := C.exists_integral_norm t ht
  exact ⟨C.scalarPoint t m hm, C.scalarPoint_mem_K t m hm hv, C.scalarPoint_mem_T t m hm,
    C.scalarPoint_commute t m hm, rfl⟩

/-- The multiplier of a point of the hyperspecial level has valuation one at every index. -/
theorem valuation_scalar_multiplier_of_mem_K {k : C.G} (hk : k ∈ C.K.subgroup)
    (w : C.unitary.W) :
    ValuativeRel.valuation (C.unitary.B w) (C.scalar (C.multiplier k : S) w) = 1 := by
  have hk' : (C.matrixUnit k).val ∈ C.unitary.order ∧
      ((C.matrixUnit k)⁻¹).val ∈ C.unitary.order := hk
  have h1 := C.valuation_scalar_multiplier_le_one hk'.1 w
  have h2 := C.valuation_scalar_multiplier_le_one (g := k⁻¹) (by rw [map_inv]; exact hk'.2) w
  refine valuation_eq_one_of_mul_eq_one ?_ h1 h2
  have he : C.scalar (C.multiplier k : S) * C.scalar ((C.multiplier k)⁻¹ : Sˣ) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  rw [map_inv]
  exact congrFun he w

/-- Every multiplier of the hyperspecial level is that of a central diagonal point of it. -/
theorem exists_central_of_mem_K {k : C.G} (hk : k ∈ C.K.subgroup) :
    ∃ z ∈ C.K.subgroup, z ∈ C.T ∧ (∀ g, z * g = g * z) ∧ C.multiplier z = C.multiplier k :=
  C.exists_central_of_valuation_eq_one _ (C.valuation_scalar_multiplier_of_mem_K hk)

/-- The Cartan decomposition in the form of double cosets through the diagonal torus. -/
theorem exists_mem_T_doubleCoset (g : C.G) :
    ∃ t ∈ C.T, g ∈ DoubleCoset.doubleCoset t (C.K.subgroup : Set C.G) C.K.subgroup := by
  obtain ⟨k₁, hk₁, t, ht, k₂, hk₂, rfl⟩ := C.cartan g
  exact ⟨t, ht, DoubleCoset.mem_doubleCoset.mpr ⟨k₁, hk₁, k₂, hk₂, rfl⟩⟩

end SimilitudeModel

section Chart

variable {F₀ : Type*} [Field F₀] [CharZero F₀] [TopologicalSpace F₀] [ValuativeRel F₀]
  [IsNonarchimedeanLocalField F₀] {I : Type*}
  {F : I → Type*} [∀ i, Field (F i)] [∀ i, CharZero (F i)] [∀ i, Algebra F₀ (F i)]
  [∀ i, TopologicalSpace (F i)] [∀ i, ValuativeRel (F i)]
  [∀ i, IsNonarchimedeanLocalField (F i)]
  {n : ℕ} [NeZero n] (D : SimilitudeChartDatum (F₀ := F₀) F n)

namespace SimilitudeChartDatum

/-- Every multiplier of the ordinary product level is that of a central torus point of it. -/
theorem exists_central₀ (k : D.P₀) (hk : k ∈ D.K₀) :
    ∃ z ∈ D.K₀, z ∈ D.torusι₀.range ∧ (∀ g, z * g = g * z) ∧ D.ν₀ z = D.ν₀ k := by
  have hk' : ∀ i, k i ∈ (D.relative i).base.K.subgroup := fun i =>
    (Subgroup.mem_pi _).mp hk i (Set.mem_univ i)
  choose z hzK hzT hzc hzν using fun i => (D.relative i).base.exists_central_of_mem_K (hk' i)
  refine ⟨z, (Subgroup.mem_pi _).mpr fun i _ => hzK i, ⟨fun i => ⟨z i, hzT i⟩, rfl⟩, ?_, ?_⟩
  · intro g
    funext i
    exact hzc i (g i)
  · funext i
    exact hzν i

/-- Every multiplier of the extension product level is that of a central torus point of it. -/
theorem exists_centralₑ (k : D.Pₑ) (hk : k ∈ D.Kₑ) :
    ∃ z ∈ D.Kₑ, z ∈ D.torusιₑ.range ∧ (∀ g, z * g = g * z) ∧ D.νₑ z = D.νₑ k := by
  have hk' : ∀ i, k i ∈ (D.relative i).upper.K.subgroup := fun i =>
    (Subgroup.mem_pi _).mp hk i (Set.mem_univ i)
  choose z hzK hzT hzc hzν using fun i => (D.relative i).upper.exists_central_of_mem_K (hk' i)
  refine ⟨z, (Subgroup.mem_pi _).mpr fun i _ => hzK i, ⟨fun i => ⟨z i, hzT i⟩, rfl⟩, ?_, ?_⟩
  · intro g
    funext i
    exact hzc i (g i)
  · funext i
    exact hzν i

/-- The product Cartan decomposition of the ordinary ambient group. -/
theorem exists_torus_doubleCoset₀ (x : D.P₀) :
    ∃ t ∈ D.torusι₀.range, x ∈ DoubleCoset.doubleCoset t (D.K₀ : Set D.P₀) D.K₀ := by
  choose k₁ hk₁ t ht k₂ hk₂ hx using fun i => (D.relative i).base.cartan (x i)
  refine ⟨fun i => t i, ⟨fun i => ⟨t i, ht i⟩, rfl⟩, DoubleCoset.mem_doubleCoset.mpr
    ⟨k₁, (Subgroup.mem_pi _).mpr fun i _ => hk₁ i, k₂, (Subgroup.mem_pi _).mpr fun i _ => hk₂ i,
      funext hx⟩⟩

/-- The product Cartan decomposition of the extension ambient group. -/
theorem exists_torus_doubleCosetₑ (x : D.Pₑ) :
    ∃ t ∈ D.torusιₑ.range, x ∈ DoubleCoset.doubleCoset t (D.Kₑ : Set D.Pₑ) D.Kₑ := by
  choose k₁ hk₁ t ht k₂ hk₂ hx using fun i => (D.relative i).upper.cartan (x i)
  refine ⟨fun i => t i, ⟨fun i => ⟨t i, ht i⟩, rfl⟩, DoubleCoset.mem_doubleCoset.mpr
    ⟨k₁, (Subgroup.mem_pi _).mpr fun i _ => hk₁ i, k₂, (Subgroup.mem_pi _).mpr fun i _ => hk₂ i,
      funext hx⟩⟩

variable (c : ChartMultiplierConstraint)

/-- Ambient double cosets through ordinary chart points restrict to chart double cosets. -/
theorem ambientDoubleCosetRestricts₀ : AmbientDoubleCosetRestricts (D.J₀ c) D.K₀ :=
  ambientDoubleCosetRestricts_of_central D.ν₀ (D.C₀ c) D.K₀ fun k hk => by
    obtain ⟨z, hzK, -, hzc, hzν⟩ := D.exists_central₀ k hk
    exact ⟨z, hzK, hzc, hzν⟩

/-- Ambient double cosets through extension chart points restrict to chart double cosets. -/
theorem ambientDoubleCosetRestrictsₑ : AmbientDoubleCosetRestricts (D.Jₑ c) D.Kₑ :=
  ambientDoubleCosetRestricts_of_central D.νₑ (D.Cₑ c) D.Kₑ fun k hk => by
    obtain ⟨z, hzK, -, hzc, hzν⟩ := D.exists_centralₑ k hk
    exact ⟨z, hzK, hzc, hzν⟩

/-- Every ordinary chart point lies in the product double coset of a chart torus point. -/
theorem exists_chartTorus_doubleCoset₀ (x : D.J₀ c) :
    ∃ t : D.T₀, D.torusι₀ t ∈ D.J₀ c ∧
      x.val ∈ DoubleCoset.doubleCoset (D.torusι₀ t) (D.K₀ : Set D.P₀) D.K₀ := by
  obtain ⟨_, ⟨t, rfl⟩, ht, hx⟩ := exists_torus_doubleCoset_of_central D.ν₀ (D.C₀ c) D.K₀
    D.torusι₀.range D.exists_torus_doubleCoset₀ D.exists_central₀ x.val x.property
  exact ⟨t, ht, hx⟩

/-- Every extension chart point lies in the product double coset of a chart torus point. -/
theorem exists_chartTorus_doubleCosetₑ (x : D.Jₑ c) :
    ∃ t : D.Tₑ, D.torusιₑ t ∈ D.Jₑ c ∧
      x.val ∈ DoubleCoset.doubleCoset (D.torusιₑ t) (D.Kₑ : Set D.Pₑ) D.Kₑ := by
  obtain ⟨_, ⟨t, rfl⟩, ht, hx⟩ := exists_torus_doubleCoset_of_central D.νₑ (D.Cₑ c) D.Kₑ
    D.torusιₑ.range D.exists_torus_doubleCosetₑ D.exists_centralₑ x.val x.property
  exact ⟨t, ht, hx⟩

end SimilitudeChartDatum

end Chart

end Langlands.BaseChange.Unitary
