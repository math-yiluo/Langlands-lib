import Langlands.Covering.KazhdanPatterson.MatsumotoSigns
import Langlands.Covering.KazhdanPatterson.MatsumotoMatrices
import Langlands.Covering.KazhdanPatterson.KPWhittakerSimpleTameMatrix
import Langlands.Covering.KazhdanPatterson.KPTorusFunctionalCoordinates
import Langlands.Covering.KazhdanPatterson.KPWhittakerTameTorusQuotient

/-! # Classes of torus evaluations under a simple intertwiner -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)
open Langlands.ClassFieldTheory.Local (localUniformizer normalizedUnitOrder normalizedUnitOrder_pos_iff)
open Langlands.Covering.BrylinskiDeligne.LocalTorusCover (orderHom orderHom_localUniformizer)
open MeasureTheory MeasureTheory.Measure
open HarmonicAnalysis (UnitaryAdditiveCharacter)
open scoped ValuativeRel

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The uniformizer `ϖ` as a unit. -/
local notation "ϖ₀" => Units.mk0 (LocalField.uniformizer F) (LocalField.uniformizer_ne_zero F)

section Order

/-- The normalized order of `LocalField.uniformizer F` is `1`. -/
theorem toAdd_orderHom_uniformizer : (orderHom F ϖ₀).toAdd = 1 := by
  have hord : ∀ (t : Fˣ) (k : ℤ), FML.ord F (t : F) = k →
      (orderHom F t).toAdd = k * (orderHom F ϖ₀).toAdd := by
    intro t k hk
    have hu : t * ϖ₀ ^ (-k) ∈ (orderHom F).ker := by
      rw [← unitGroup_eq_ker_orderHom_of_localField, FML.mem_unitGroup_iff_ord_eq_zero,
        Units.val_mul, FML.ord_mul, hk, Units.val_zpow_eq_zpow_val, Units.val_mk0,
        ord_uniformizer_zpow, ← WithTop.coe_add, add_neg_cancel]
      rfl
    have h := congrArg Multiplicative.toAdd (MonoidHom.mem_ker.mp hu)
    rw [map_mul, map_zpow, toAdd_mul, toAdd_zpow, toAdd_one, smul_eq_mul] at h
    linarith
  have hd : 0 < (orderHom F ϖ₀).toAdd := by
    change 0 < normalizedUnitOrder F (.ofMul ϖ₀)
    rw [normalizedUnitOrder_pos_iff, ← FML.ord_lt_ord_iff, FML.ord_one, Units.val_mk0,
      LocalField.ord_uniformizer]
    exact_mod_cast zero_lt_one
  have hπ0 : ((localUniformizer F : Fˣ) : F) ≠ 0 := (localUniformizer F).ne_zero
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp ((FML.ord_ne_top_iff F).mpr hπ0)
  have h1 := hord (localUniformizer F) k hk.symm
  rw [orderHom_localUniformizer, toAdd_ofAdd] at h1
  have hdvd : (orderHom F ϖ₀).toAdd ∣ 1 := ⟨k, by linarith⟩
  exact Int.eq_one_of_dvd_one hd.le hdvd

/-- The normalized order of `t` used by `kpDiagonalOrder` is its order `FML.ord`. -/
theorem toAdd_orderHom_of_ord {t : Fˣ} {k : ℤ} (hk : FML.ord F (t : F) = k) :
    (orderHom F t).toAdd = k := by
  have hu : t * ϖ₀ ^ (-k) ∈ (orderHom F).ker := by
    rw [← unitGroup_eq_ker_orderHom_of_localField, FML.mem_unitGroup_iff_ord_eq_zero,
      Units.val_mul, FML.ord_mul, hk, Units.val_zpow_eq_zpow_val, Units.val_mk0,
      ord_uniformizer_zpow, ← WithTop.coe_add, add_neg_cancel]
    rfl
  have h := congrArg Multiplicative.toAdd (MonoidHom.mem_ker.mp hu)
  rw [map_mul, map_zpow, toAdd_mul, toAdd_zpow, toAdd_one, smul_eq_mul,
    toAdd_orderHom_uniformizer] at h
  linarith

theorem kpDiagonalOrder_mul {m : ℕ} (s t : Fin m → Fˣ) :
    kpDiagonalOrder (s * t) = kpDiagonalOrder s + kpDiagonalOrder t := by
  funext j
  simp only [kpDiagonalOrder, Pi.mul_apply, map_mul, toAdd_mul, Pi.add_apply]

theorem kpDiagonalOrder_apply_of_ord {m : ℕ} (t : Fin m → Fˣ) (j : Fin m) {k : ℤ}
    (hk : FML.ord F ((t j : Fˣ) : F) = k) : kpDiagonalOrder t j = k :=
  toAdd_orderHom_of_ord hk

end Order

section Classes

variable {r n : ℕ} [NeZero n] {σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F)}

local notation "T̃" => leviPreimage (BlockShape.singletons (r + 1)) σ

variable (σ) in
/-- The class of an element of the covered torus in `ℤ^{r+1}/Λ`: the lattice class of the orders
of its diagonal coordinates. -/
def kpTameClass (c : ℤ) (x : T̃) : KPWhittakerLatticeQuotient (r + 1) n c :=
  kpWhittakerLatticeClass (r + 1) n c (kpDiagonalOrder (torusUnits σ x))

/-- Two elements have the same class exactly when they lie in the same coset of the tame
inducing subgroup (`kpWhittakerTameTorusQuotientEquiv`). -/
theorem kpTameClass_eq_iff (c : ℤ) (x y : T̃) :
    kpTameClass σ c x = kpTameClass σ c y ↔ x⁻¹ * y ∈ kpTameInducingSubgroup σ c := by
  have h := (kpWhittakerTameTorusQuotientEquiv c σ).injective.eq_iff
    (a := (QuotientGroup.mk x : T̃ ⧸ kpTameInducingSubgroup σ c)) (b := QuotientGroup.mk y)
  rw [kpWhittakerTameTorusQuotientEquiv_mk, kpWhittakerTameTorusQuotientEquiv_mk,
    QuotientGroup.eq] at h
  exact h

theorem kpTameClass_surjective (c : ℤ) : Function.Surjective (kpTameClass σ c) := by
  intro a
  obtain ⟨q, hq⟩ := (kpWhittakerTameTorusQuotientEquiv c σ).surjective a
  induction q using QuotientGroup.induction_on with
  | H x => exact ⟨x, hq⟩

/-- The order vector `-k e_i + k e_{i+1}` of the simple coroot direction. -/
def kpSimpleRootShift (i : Fin r) (k : ℤ) : Fin (r + 1) → ℤ :=
  fun j => if j = i.castSucc then -k else if j = i.succ then k else 0

omit [NeZero n] in
/-- The orders of the coordinates of `γ_t` for `ord t = k`. -/
theorem kpDiagonalOrder_torusUnits_kpSimpleGaussTorus (hn : (n : F) ≠ 0) (i : Fin r)
    {g : σ.Extension} (hg : projection σ g = permutation (r + 1) F (simpleSwap i)) (t : Fˣ)
    {k : ℤ} (hk : FML.ord F (t : F) = k) :
    kpDiagonalOrder (torusUnits σ (kpSimpleGaussTorus hn i hg t)) = kpSimpleRootShift i k := by
  funext j
  have hab := simpleSwap_castSucc_ne_succ i
  rw [torusUnits_kpSimpleGaussTorus]
  by_cases h1 : j = i.castSucc
  · subst h1
    simp only [kpSimpleRootShift, ↓reduceIte]
    apply kpDiagonalOrder_apply_of_ord
    simp only [↓reduceIte]
    rw [Units.val_neg, FML.ord_neg, Units.val_inv_eq_inv_val, ord_inv_of_eq hk]
  · by_cases h2 : j = i.succ
    · subst h2
      simp only [kpSimpleRootShift, h1, ↓reduceIte]
      apply kpDiagonalOrder_apply_of_ord
      simp only [h1, ↓reduceIte]
      exact hk
    · simp only [kpSimpleRootShift, h1, h2, ↓reduceIte]
      apply kpDiagonalOrder_apply_of_ord
      simp only [h1, h2, ↓reduceIte, Units.val_one, FML.ord_one]
      rfl

omit [NeZero n] in
theorem kpDiagonalOrder_torusUnits_torusPermutationConj {w : Equiv.Perm (Fin (r + 1))}
    {g : σ.Extension} (hg : projection σ g = permutation (r + 1) F w) (b : T̃) :
    kpDiagonalOrder (torusUnits σ (torusPermutationConj σ hg b)) =
      kpDiagonalOrder (torusUnits σ b) ∘ w := by
  rw [torusUnits_torusPermutationConj]
  rfl

omit [NeZero n] in
/-- The order `e` of the simple-root ratio of `g⁻¹ b g` is `m_{i+1} - m_i`, where `m` is the order
vector of `b`. -/
theorem kpDiagonalOrder_succ_sub_castSucc {i : Fin r} {g : σ.Extension}
    (hg : projection σ g = permutation (r + 1) F (simpleSwap i)) (b : T̃) {e : ℤ}
    (he : FML.ord F ((torusUnits σ (torusPermutationConj σ hg b) i.castSucc *
      (torusUnits σ (torusPermutationConj σ hg b) i.succ)⁻¹ : Fˣ) : F) = e) :
    kpDiagonalOrder (torusUnits σ b) i.succ - kpDiagonalOrder (torusUnits σ b) i.castSucc = e := by
  have h := toAdd_orderHom_of_ord he
  rw [map_mul, map_inv, toAdd_mul, toAdd_inv] at h
  have h1 := congrFun (kpDiagonalOrder_torusUnits_torusPermutationConj hg b) i.castSucc
  have h2 := congrFun (kpDiagonalOrder_torusUnits_torusPermutationConj hg b) i.succ
  rw [Function.comp_apply, Matsumoto.simpleSwap_castSucc] at h1
  rw [Function.comp_apply, Matsumoto.simpleSwap_succ] at h2
  change kpDiagonalOrder _ i.castSucc + -kpDiagonalOrder _ i.succ = e at h
  rw [h1, h2] at h
  linarith

/-- The dot action of the simple transposition on an order vector. -/
theorem kpDotAction_simpleSwap_apply (i : Fin r) (m : Fin (r + 1) → ℤ) (j : Fin (r + 1)) :
    kpDotAction (simpleSwap i) m j =
      (m ∘ simpleSwap i) j + kpSimpleRootShift i 1 j := by
  have hab := simpleSwap_castSucc_ne_succ i
  have hs : (simpleSwap i).symm = simpleSwap i := Equiv.symm_swap _ _
  simp only [kpDotAction, hs, Function.comp_apply, kpWhittakerRho, kpSimpleRootShift]
  by_cases h1 : j = i.castSucc
  · subst h1
    simp only [Matsumoto.simpleSwap_castSucc, ↓reduceIte, Fin.val_succ, Fin.val_castSucc]
    push_cast; ring
  · by_cases h2 : j = i.succ
    · subst h2
      simp only [Matsumoto.simpleSwap_succ, h1, ↓reduceIte, Fin.val_succ, Fin.val_castSucc]
      push_cast; ring
    · simp only [Matsumoto.simpleSwap_apply_of_ne _ h1 h2, h1, h2, ↓reduceIte]
      ring

variable (hn : (n : F) ≠ 0) (i : Fin r) {g : σ.Extension}
  (hg : projection σ g = permutation (r + 1) F (simpleSwap i))

omit [NeZero n] in
/-- The Gauss term of `I♯(ev_b)` is at the class `s_i [class b]`. -/
theorem kpTameClass_conj_mul_kpSimpleGaussTorus (c : ℤ) (b : T̃) :
    kpTameClass σ c (torusPermutationConj σ hg b * kpSimpleGaussTorus hn i hg ϖ₀) =
      simpleSwap i • kpTameClass σ c b := by
  have hk : FML.ord F ((ϖ₀ : Fˣ) : F) = ((1 : ℤ) : WithTop ℤ) := LocalField.ord_uniformizer F
  simp only [kpTameClass, kpWhittakerLatticeClass_smul, map_mul, kpDiagonalOrder_mul,
    kpDiagonalOrder_torusUnits_torusPermutationConj,
    kpDiagonalOrder_torusUnits_kpSimpleGaussTorus hn i hg ϖ₀ hk]
  congr 1
  funext j
  rw [kpDotAction_simpleSwap_apply]
  rfl

/-- The nonpositive-shell term of `I♯(ev_b)` is at the class of `b`. -/
theorem kpTameClass_conj_mul_kpSimpleGaussTorus_surviving (c : ℤ) (b : T̃) {e : ℤ}
    (he : FML.ord F ((torusUnits σ (torusPermutationConj σ hg b) i.castSucc *
      (torusUnits σ (torusPermutationConj σ hg b) i.succ)⁻¹ : Fˣ) : F) = e) :
    kpTameClass σ c (torusPermutationConj σ hg b *
      kpSimpleGaussTorus hn i hg (ϖ₀ ^ (-((kpSurvivingShellIndex n e : ℕ) : ℤ)))) =
      kpTameClass σ c b := by
  have hab := simpleSwap_castSucc_ne_succ i
  set j₀ : ℤ := ((kpSurvivingShellIndex n e : ℕ) : ℤ)
  have hj₀ : (n : ℤ) ∣ e + j₀ := (dvd_add_iff_eq_kpSurvivingShellIndex e _).mpr rfl
  have hk : FML.ord F ((ϖ₀ ^ (-j₀) : Fˣ) : F) = ((-j₀ : ℤ) : WithTop ℤ) := by
    rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, ord_uniformizer_zpow]
  have hm := kpDiagonalOrder_succ_sub_castSucc hg b he
  simp only [kpTameClass, map_mul, kpDiagonalOrder_mul,
    kpDiagonalOrder_torusUnits_torusPermutationConj,
    kpDiagonalOrder_torusUnits_kpSimpleGaussTorus hn i hg _ hk]
  rw [kpWhittakerLatticeClass_eq_iff]
  apply mem_kpWhittakerLattice_of_dvd
  intro j
  simp only [Pi.sub_apply, Pi.add_apply, Function.comp_apply, kpSimpleRootShift]
  by_cases h1 : j = i.castSucc
  · subst h1
    simp only [Matsumoto.simpleSwap_castSucc, ↓reduceIte]
    have : kpDiagonalOrder (torusUnits σ b) i.castSucc -
        (kpDiagonalOrder (torusUnits σ b) i.succ + -(-j₀)) = -(e + j₀) := by linarith
    rw [this]; exact dvd_neg.mpr hj₀
  · by_cases h2 : j = i.succ
    · subst h2
      simp only [Matsumoto.simpleSwap_succ, h1, ↓reduceIte]
      have : kpDiagonalOrder (torusUnits σ b) i.succ -
          (kpDiagonalOrder (torusUnits σ b) i.castSucc + -j₀) = e + j₀ := by linarith
      rw [this]; exact hj₀
    · simp only [Matsumoto.simpleSwap_apply_of_ne _ h1 h2, h1, h2, ↓reduceIte, add_zero, sub_self]
      exact dvd_zero _

omit [NeZero n] in
/-- The class of `b` is fixed by `s_i` exactly when `n ∣ e - 1`. -/
theorem kpTameClass_fixed_iff (c : ℤ) (b : T̃) {e : ℤ}
    (he : FML.ord F ((torusUnits σ (torusPermutationConj σ hg b) i.castSucc *
      (torusUnits σ (torusPermutationConj σ hg b) i.succ)⁻¹ : Fˣ) : F) = e) :
    simpleSwap i • kpTameClass σ c b = kpTameClass σ c b ↔ (n : ℤ) ∣ e - 1 := by
  have hab := simpleSwap_castSucc_ne_succ i
  have hm := kpDiagonalOrder_succ_sub_castSucc hg b he
  rw [kpTameClass, kpWhittakerLatticeClass_fixed_iff]
  constructor
  · intro h
    have h1 := h i.castSucc
    rw [kpDotAction_simpleSwap_apply] at h1
    simp only [Function.comp_apply, kpSimpleRootShift, Matsumoto.simpleSwap_castSucc,
      ↓reduceIte] at h1
    have : kpDiagonalOrder (torusUnits σ b) i.succ + -1 - kpDiagonalOrder (torusUnits σ b)
        i.castSucc = e - 1 := by linarith
    rwa [this] at h1
  · intro h j
    rw [kpDotAction_simpleSwap_apply]
    simp only [Function.comp_apply, kpSimpleRootShift]
    by_cases h1 : j = i.castSucc
    · subst h1
      simp only [Matsumoto.simpleSwap_castSucc, ↓reduceIte]
      have : kpDiagonalOrder (torusUnits σ b) i.succ + -1 - kpDiagonalOrder (torusUnits σ b)
          i.castSucc = e - 1 := by linarith
      rwa [this]
    · by_cases h2 : j = i.succ
      · subst h2
        simp only [Matsumoto.simpleSwap_succ, h1, ↓reduceIte]
        have : kpDiagonalOrder (torusUnits σ b) i.castSucc + 1 - kpDiagonalOrder (torusUnits σ b)
            i.succ = -(e - 1) := by linarith
        rw [this]; exact dvd_neg.mpr h
      · simp only [Matsumoto.simpleSwap_apply_of_ne _ h1 h2, h1, h2, ↓reduceIte, add_zero, sub_self]
        exact dvd_zero _

omit [NeZero n] in
/-- The orders of the coordinates of `x' x⁻¹` for `x` with coordinate `u` at position `i`. -/
theorem kpDiagonalOrder_mulSingle_mul_inv (i : Fin r) (u : Fˣ) {k : ℤ}
    (hk : FML.ord F (u : F) = k) :
    kpDiagonalOrder (Pi.mulSingle i.succ u * (Pi.mulSingle i.castSucc u)⁻¹) =
      kpSimpleRootShift i k := by
  have hab := simpleSwap_castSucc_ne_succ i
  funext j
  by_cases h1 : j = i.castSucc
  · subst h1
    simp only [kpSimpleRootShift, ↓reduceIte]
    apply kpDiagonalOrder_apply_of_ord
    rw [Pi.mul_apply, Pi.inv_apply, Pi.mulSingle_eq_of_ne hab, Pi.mulSingle_eq_same, one_mul,
      Units.val_inv_eq_inv_val, ord_inv_of_eq hk]
  · by_cases h2 : j = i.succ
    · subst h2
      simp only [kpSimpleRootShift, h1, ↓reduceIte]
      apply kpDiagonalOrder_apply_of_ord
      rw [Pi.mul_apply, Pi.inv_apply, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hab.symm,
        inv_one, mul_one]
      exact hk
    · simp only [kpSimpleRootShift, h1, h2, ↓reduceIte]
      apply kpDiagonalOrder_apply_of_ord
      rw [Pi.mul_apply, Pi.inv_apply, Pi.mulSingle_eq_of_ne h2, Pi.mulSingle_eq_of_ne h1, inv_one,
        mul_one, Units.val_one, FML.ord_one]
      rfl

/-- The partner `b₂` of `b` lies in the class `s_i [class b]`. -/
theorem kpTameClass_kpSimplePartner (c : ℤ) (b : T̃) {e : ℤ}
    (he : FML.ord F ((torusUnits σ (torusPermutationConj σ hg b) i.castSucc *
      (torusUnits σ (torusPermutationConj σ hg b) i.succ)⁻¹ : Fˣ) : F) = e) :
    kpTameClass σ c (kpSimplePartner σ i hg ((kpSurvivingShellIndex n e : ℕ) : ℤ) b) =
      simpleSwap i • kpTameClass σ c b := by
  set j₀ : ℤ := ((kpSurvivingShellIndex n e : ℕ) : ℤ)
  have hj₀ : (n : ℤ) ∣ e + j₀ := (dvd_add_iff_eq_kpSurvivingShellIndex e _).mpr rfl
  have hm := kpDiagonalOrder_succ_sub_castSucc hg b he
  set p := kpSimplePartner σ i hg j₀ b
  set m := kpDiagonalOrder (torusUnits σ b)
  have hu : FML.ord F ((ϖ₀ ^ (-(j₀ + 1)) : Fˣ) : F) = ((-(j₀ + 1) : ℤ) : WithTop ℤ) := by
    rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, ord_uniformizer_zpow]
  have hx : torusUnits σ (kpSimplePartnerShift σ i j₀) =
      Pi.mulSingle i.castSucc (ϖ₀ ^ (-(j₀ + 1))) := torusUnits_torusSection σ _
  have hx' := torusUnits_torusPermutationConj_mulSingle hg hx
  have hconj : kpDiagonalOrder (torusUnits σ (torusPermutationConj σ hg p)) =
      m ∘ simpleSwap i + kpSimpleRootShift i (-(j₀ + 1)) := by
    rw [torusPermutationConj_kpSimplePartner, map_mul, map_mul, map_inv, hx', hx,
      kpDiagonalOrder_mul, kpDiagonalOrder_torusUnits_torusPermutationConj,
      kpDiagonalOrder_mulSingle_mul_inv i _ hu]
  have hp : ∀ j, kpDiagonalOrder (torusUnits σ p) j =
      (m ∘ simpleSwap i + kpSimpleRootShift i (-(j₀ + 1))) (simpleSwap i j) := by
    intro j
    rw [← hconj, kpDiagonalOrder_torusUnits_torusPermutationConj, Function.comp_apply]
    simp [simpleSwap]
  simp only [kpTameClass, kpWhittakerLatticeClass_smul]
  rw [kpWhittakerLatticeClass_eq_iff]
  apply mem_kpWhittakerLattice_of_dvd
  intro j
  rw [Pi.sub_apply, kpDotAction_simpleSwap_apply, hp]
  have hab := simpleSwap_castSucc_ne_succ i
  simp only [Pi.add_apply, Function.comp_apply, kpSimpleRootShift]
  by_cases h1 : j = i.castSucc
  · subst h1
    simp only [Matsumoto.simpleSwap_castSucc, Matsumoto.simpleSwap_succ, hab.symm, ↓reduceIte]
    have : m i.succ + -1 - (m i.castSucc + -(j₀ + 1)) = e + j₀ := by linarith
    rw [this]; exact hj₀
  · by_cases h2 : j = i.succ
    · subst h2
      simp only [Matsumoto.simpleSwap_castSucc, Matsumoto.simpleSwap_succ, h1, ↓reduceIte]
      have : m i.castSucc + 1 - (m i.succ + -(-(j₀ + 1))) = -(e + j₀) := by linarith
      rw [this]; exact dvd_neg.mpr hj₀
    · simp only [Matsumoto.simpleSwap_apply_of_ne _ h1 h2, h1, h2, ↓reduceIte]
      simp [m]

end Classes

section Range

variable {r n : ℕ} [NeZero n] {σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "T̃" => leviPreimage (BlockShape.singletons (r + 1)) σ

variable (hn : (n : F) ≠ 0) (P : KPPrincipalSeriesCharacter σ D ε) (i : Fin r) {g : σ.Extension}
  (hg : projection σ g = permutation (r + 1) F (simpleSwap i))
  (hζ : (primitiveRoots n F).Nonempty) {H : Fˣ →* Fˣ →* rootsOfUnity n F}
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (ψ : UnitaryAdditiveCharacter F)

/-- A torus evaluation vanishes on the delta vector of an element of a different class. -/
theorem torusEvaluation_torusDelta_eq_zero_of_kpTameClass_ne {c : ℤ}
    (hT : P.subgroup = kpTameInducingSubgroup σ c) {x z : T̃}
    (h : kpTameClass σ c x ≠ kpTameClass σ c z) :
    letI := D.topology
    P.torusEvaluation z (P.torusDelta hn x) = 0 := by
  apply KPPrincipalSeriesCharacter.torusEvaluation_torusDelta_of_not_mem hn P
  intro hz
  apply h
  rw [kpTameClass_eq_iff, ← hT]
  exact (P.subgroup_normal).mem_comm hz

/-- A torus evaluation does not vanish on the delta vector of an element of the same class. -/
theorem torusEvaluation_torusDelta_ne_zero_of_kpTameClass_eq {c : ℤ}
    (hT : P.subgroup = kpTameInducingSubgroup σ c) {x z : T̃}
    (h : kpTameClass σ c x = kpTameClass σ c z) :
    letI := D.topology
    P.torusEvaluation z (P.torusDelta hn x) ≠ 0 := by
  rw [KPPrincipalSeriesCharacter.torusEvaluation_torusDelta_ne_zero_iff]
  rw [kpTameClass_eq_iff, ← hT] at h
  exact (P.subgroup_normal).mem_comm h

set_option maxHeartbeats 4000000 in
include hH in
/-- **Support of a row.** In the exceptional case, `I♯(ev_b)` vanishes on the delta vector of
every element whose class is neither the class of `b` nor its image under `s_i`. -/
theorem kpWhittakerTranspose_simple_torusEvaluation_torusDelta_eq_zero [Fintype 𝓀[F]]
    (μF : @Measure F (borel F)) (hμF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure)
    (hnull : μF {0} = 0)
    (I : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg))
    (hI : HasKPIntertwiningIntegral hn P hg (kpInversionMeasure D hn hg μF) I)
    [FiniteDimensional ℂ P.torusRepresentation.obj.obj]
    (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin (r + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
    (hP : IsKPExceptionalCharacter σ H c hA hσ P.centralCharacter)
    (hJ : KPSimpleUnitsCompatible P i hg)
    (hψ0 : ∀ z ∈ FML.lattice F 0, ψ.complex z = 1) {y : F}
    (hy : ((-1 : ℤ) : WithTop ℤ) ≤ FML.ord F y) (hψy : ψ.complex y ≠ 1)
    (hT : P.subgroup = kpTameInducingSubgroup σ c) (b x : T̃)
    (h1 : kpTameClass σ c x ≠ kpTameClass σ c b)
    (h2 : kpTameClass σ c x ≠ simpleSwap i • kpTameClass σ c b) :
    letI := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    letI : NonarchimedeanGroup (GeneralLinear (r + 1) F) :=
      LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
    letI : T2Space (GeneralLinear (r + 1) F) := LocalFieldTopology.generalLinear_t2Space F (r + 1)
    letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
    letI : T2Space σ.Extension := D.t2Space
    ∀ [MeasurableSpace (kpWhittakerSubgroup σ D hn)] [BorelSpace (kpWhittakerSubgroup σ D hn)]
      (μ : Measure (kpWhittakerSubgroup σ D hn)) [IsMulLeftInvariant μ] [IsMulRightInvariant μ]
      [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure],
      kpWhittakerTranspose hn ψ I μ ((P.weylTwist hg).torusEvaluation b)
        (P.torusDelta hn x) = 0 := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : NonarchimedeanGroup (GeneralLinear (r + 1) F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
  let : T2Space (GeneralLinear (r + 1) F) := LocalFieldTopology.generalLinear_t2Space F (r + 1)
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : T2Space σ.Extension := D.t2Space
  intro _ _ μ _ _ _ _
  obtain ⟨e, he⟩ := WithTop.ne_top_iff_exists.mp ((FML.ord_ne_top_iff F).mpr
    ((torusUnits σ (torusPermutationConj σ hg b) i.castSucc *
      (torusUnits σ (torusPermutationConj σ hg b) i.succ)⁻¹ : Fˣ)).ne_zero)
  have h := kpWhittakerTranspose_simple_torusEvaluation_of_exceptional hn P i hg hζ hH ψ μF hμF
    hnull I hI b c hA hσ hn1 hP hJ hψ0 hy hψy he.symm μ (P.torusDelta hn x)
  rw [h, torusEvaluation_torusDelta_eq_zero_of_kpTameClass_ne hn P hT
      (by rw [kpTameClass_conj_mul_kpSimpleGaussTorus hn i hg c b]; exact h2),
    torusEvaluation_torusDelta_eq_zero_of_kpTameClass_ne hn P hT
      (by rw [kpTameClass_conj_mul_kpSimpleGaussTorus_surviving hn i hg c b he.symm]; exact h1)]
  ring

set_option maxHeartbeats 4000000 in
include hH in
/-- **Fixed classes in the range.** In the exceptional case, every functional in the range of
`I♯` vanishes on the delta vector of an element whose class is fixed by `s_i`. -/
theorem kpWhittakerTranspose_simple_range_torusDelta_eq_zero_of_fixed [Fintype 𝓀[F]]
    (μF : @Measure F (borel F)) (hμF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure)
    (hnull : μF {0} = 0)
    (I : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg))
    (hI : HasKPIntertwiningIntegral hn P hg (kpInversionMeasure D hn hg μF) I)
    [FiniteDimensional ℂ P.torusRepresentation.obj.obj]
    (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin (r + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
    (hP : IsKPExceptionalCharacter σ H c hA hσ P.centralCharacter)
    (hJ : KPSimpleUnitsCompatible P i hg)
    (hψ0 : ∀ z ∈ FML.lattice F 0, ψ.complex z = 1) {y : F}
    (hy : ((-1 : ℤ) : WithTop ℤ) ≤ FML.ord F y) (hψy : ψ.complex y ≠ 1)
    (hT : P.subgroup = kpTameInducingSubgroup σ c) (x : T̃)
    (hx : simpleSwap i • kpTameClass σ c x = kpTameClass σ c x) :
    letI := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    letI : NonarchimedeanGroup (GeneralLinear (r + 1) F) :=
      LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
    letI : T2Space (GeneralLinear (r + 1) F) := LocalFieldTopology.generalLinear_t2Space F (r + 1)
    letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
    letI : T2Space σ.Extension := D.t2Space
    ∀ [MeasurableSpace (kpWhittakerSubgroup σ D hn)] [BorelSpace (kpWhittakerSubgroup σ D hn)]
      (μ : Measure (kpWhittakerSubgroup σ D hn)) [IsMulLeftInvariant μ] [IsMulRightInvariant μ]
      [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure],
      ∀ ℓ ∈ LinearMap.range (kpWhittakerTranspose hn ψ I μ), ℓ (P.torusDelta hn x) = 0 := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : NonarchimedeanGroup (GeneralLinear (r + 1) F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
  let : T2Space (GeneralLinear (r + 1) F) := LocalFieldTopology.generalLinear_t2Space F (r + 1)
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : T2Space σ.Extension := D.t2Space
  intro _ _ μ _ _ _ _ ℓ hℓ
  obtain ⟨m, rfl⟩ := hℓ
  let Q := P.weylTwist hg
  have : Q.subgroup.FiniteIndex := Q.subgroup_finiteIndex hn
  let : Fintype (T̃ ⧸ Q.subgroup) := Subgroup.fintypeQuotientOfFiniteIndex
  rw [Q.eq_sum_torusEvaluationDual hn m, _root_.map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [map_smul, LinearMap.smul_apply]
  have hrow : kpWhittakerTranspose hn ψ I μ (Q.torusEvaluationDual q.out) (P.torusDelta hn x) = 0 := by
    by_cases hb : kpTameClass σ c x = kpTameClass σ c q.out
    · obtain ⟨e, he⟩ := WithTop.ne_top_iff_exists.mp ((FML.ord_ne_top_iff F).mpr
        ((torusUnits σ (torusPermutationConj σ hg q.out) i.castSucc *
          (torusUnits σ (torusPermutationConj σ hg q.out) i.succ)⁻¹ : Fˣ)).ne_zero)
      have hfix : (n : ℤ) ∣ e - 1 := by
        rw [← kpTameClass_fixed_iff i hg c q.out he.symm, ← hb]
        exact hx
      exact kpWhittakerTranspose_simple_torusEvaluation_eq_zero_of_dvd hn P i hg hζ hH ψ μF hμF
        hnull I hI q.out c hA hσ hn1 hP hJ hψ0 hy hψy he.symm hfix μ (P.torusDelta hn x)
    · refine kpWhittakerTranspose_simple_torusEvaluation_torusDelta_eq_zero hn P i hg hζ hH ψ μF hμF
        hnull I hI c hA hσ hn1 hP hJ hψ0 hy hψy hT q.out x hb ?_ μ
      intro h2
      apply hb
      rw [← hx, h2, smul_smul]
      simp [simpleSwap]
  rw [hrow, smul_zero]

omit [NeZero n] in
/-- The volume of the valuation ring for an additive Haar measure is nonzero. -/
theorem measureReal_lattice_zero_ne_zero (μF : @Measure F (borel F))
    (hμF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure) :
    letI : MeasurableSpace F := borel F
    (μF.real (FML.lattice F 0 : Set F) : ℂ) ≠ 0 := by
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  have : μF.IsAddHaarMeasure := hμF
  have hpos : 0 < μF (FML.lattice F 0 : Set F) :=
    (isOpen_lattice 0).measure_pos μF ⟨0, (FML.lattice F 0).zero_mem⟩
  have hfin : μF (FML.lattice F 0 : Set F) < ⊤ := (isCompact_lattice 0).measure_lt_top
  have h : 0 < μF.real (FML.lattice F 0 : Set F) := ENNReal.toReal_pos hpos.ne' hfin.ne
  exact_mod_cast h.ne'

set_option maxHeartbeats 8000000 in
include hH in
/-- **Free pairs in the range.** In the exceptional case, let `x` have a class moved by `s_i` and
let `x̃` lie in the class `s_i [class x]`. A functional in the range of `I♯` vanishes on the delta
vector of `x` exactly when it vanishes on the delta vector of `x̃`. Every row `I♯(ev_b)` restricted
to these two delta vectors is a multiple of the row of `b = x` (`kpSimplePartner` and
`kpWhittakerTranspose_simple_torusEvaluation_kpSimplePartner` for the class `s_i [class x]`),
whose two entries are nonzero. -/
theorem kpWhittakerTranspose_simple_range_torusDelta_eq_zero_iff [Fintype 𝓀[F]]
    (μF : @Measure F (borel F)) (hμF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure)
    (hnull : μF {0} = 0)
    (I : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg))
    (hI : HasKPIntertwiningIntegral hn P hg (kpInversionMeasure D hn hg μF) I)
    [FiniteDimensional ℂ P.torusRepresentation.obj.obj]
    (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin (r + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
    (hP : IsKPExceptionalCharacter σ H c hA hσ P.centralCharacter)
    (hJ : KPSimpleUnitsCompatible P i hg)
    (hψ0 : ∀ z ∈ FML.lattice F 0, ψ.complex z = 1) {y : F}
    (hy : ((-1 : ℤ) : WithTop ℤ) ≤ FML.ord F y) (hψy : ψ.complex y ≠ 1)
    (hT : P.subgroup = kpTameInducingSubgroup σ c) (x x' : T̃)
    (hfree : simpleSwap i • kpTameClass σ c x ≠ kpTameClass σ c x)
    (hx' : kpTameClass σ c x' = simpleSwap i • kpTameClass σ c x) :
    letI := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    letI : NonarchimedeanGroup (GeneralLinear (r + 1) F) :=
      LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
    letI : T2Space (GeneralLinear (r + 1) F) := LocalFieldTopology.generalLinear_t2Space F (r + 1)
    letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
    letI : T2Space σ.Extension := D.t2Space
    ∀ [MeasurableSpace (kpWhittakerSubgroup σ D hn)] [BorelSpace (kpWhittakerSubgroup σ D hn)]
      (μ : Measure (kpWhittakerSubgroup σ D hn)) [IsMulLeftInvariant μ] [IsMulRightInvariant μ]
      [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure],
      ∀ ℓ ∈ LinearMap.range (kpWhittakerTranspose hn ψ I μ),
        ℓ (P.torusDelta hn x) = 0 ↔ ℓ (P.torusDelta hn x') = 0 := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : NonarchimedeanGroup (GeneralLinear (r + 1) F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
  let : T2Space (GeneralLinear (r + 1) F) := LocalFieldTopology.generalLinear_t2Space F (r + 1)
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : T2Space σ.Extension := D.t2Space
  intro _ _ μ _ _ _ _ ℓ hℓ
  obtain ⟨m, rfl⟩ := hℓ
  let Q := P.weylTwist hg
  let T := kpWhittakerTranspose hn ψ I μ
  have hTQ : Q.subgroup = kpTameInducingSubgroup σ c := by
    change P.subgroup.comap (torusPermutationConj σ hg).toMonoidHom = _
    rw [hT, kpTameInducingSubgroup_comap_torusPermutationConj]
  have hss : ∀ a : KPWhittakerLatticeQuotient (r + 1) n c, simpleSwap i • simpleSwap i • a = a :=
    fun a => by rw [smul_smul, simpleSwap, Equiv.swap_mul_self, one_smul]
  -- the row of `x`
  obtain ⟨e, he⟩ := WithTop.ne_top_iff_exists.mp ((FML.ord_ne_top_iff F).mpr
    ((torusUnits σ (torusPermutationConj σ hg x) i.castSucc *
      (torusUnits σ (torusPermutationConj σ hg x) i.succ)⁻¹ : Fˣ)).ne_zero)
  have hnfix : ¬ (n : ℤ) ∣ e - 1 := fun h => hfree ((kpTameClass_fixed_iff i hg c x he.symm).mpr h)
  have hrow := kpWhittakerTranspose_simple_torusEvaluation_of_exceptional hn P i hg hζ hH ψ μF hμF
    hnull I hI x c hA hσ hn1 hP hJ hψ0 hy hψy he.symm μ
  have hc1 := kpTameClass_conj_mul_kpSimpleGaussTorus hn i hg c x
  have hc2 := kpTameClass_conj_mul_kpSimpleGaussTorus_surviving hn i hg c x he.symm
  have hV := measureReal_lattice_zero_ne_zero μF hμF
  have hq0 : (LocalField.residueCardinality F : ℂ)⁻¹ ≠ 0 := by
    have : (0 : ℝ) < (LocalField.residueCardinality F : ℝ) := by
      exact_mod_cast lt_trans zero_lt_one (LocalField.residueCardinality_gt_one F)
    exact inv_ne_zero (by exact_mod_cast this.ne')
  have hG := gaussSum_residueAddChar_ne_zero ψ.complex hψ0 hy hψy
    (kpSimpleResidueCharacter ε hn i hg hn1 H hA x ϖ₀)⁻¹
  set R₁ := T (Q.torusEvaluationDual x) (P.torusDelta hn x) with hR₁def
  set R₂ := T (Q.torusEvaluationDual x) (P.torusDelta hn x') with hR₂def
  have hR₁ : R₁ ≠ 0 := by
    have h := hrow (P.torusDelta hn x)
    change R₁ = _ at h
    have e1 := torusEvaluation_torusDelta_eq_zero_of_kpTameClass_ne hn P hT
      (x := x) (z := torusPermutationConj σ hg x * kpSimpleGaussTorus hn i hg ϖ₀)
      (by rw [hc1]; exact fun h' => hfree h'.symm)
    simp only [e1, mul_zero, zero_add] at h
    rw [h]
    exact mul_ne_zero hV (torusEvaluation_torusDelta_ne_zero_of_kpTameClass_eq hn P hT hc2.symm)
  have hR₂ : R₂ ≠ 0 := by
    have h := hrow (P.torusDelta hn x')
    change R₂ = _ at h
    have e2 := torusEvaluation_torusDelta_eq_zero_of_kpTameClass_ne hn P hT (x := x')
      (z := torusPermutationConj σ hg x *
        kpSimpleGaussTorus hn i hg (ϖ₀ ^ (-((kpSurvivingShellIndex n e : ℕ) : ℤ))))
      (by rw [hc2, hx']; exact hfree)
    simp only [e2, add_zero] at h
    rw [h]
    exact mul_ne_zero hV (mul_ne_zero (mul_ne_zero hq0 hG)
      (torusEvaluation_torusDelta_ne_zero_of_kpTameClass_eq hn P hT (by rw [hc1, hx'])))
  -- every row is a multiple of the row of `x` on the two delta vectors
  have key : ∀ b : T̃, ∃ t : ℂ, T (Q.torusEvaluationDual b) (P.torusDelta hn x) = t * R₁ ∧
      T (Q.torusEvaluationDual b) (P.torusDelta hn x') = t * R₂ := by
    intro b
    have hmul : ∀ (z w : T̃) (hz : z * w⁻¹ ∈ Q.subgroup),
        Q.torusEvaluationDual z = ((Q.character ⟨_, hz⟩ : ℂˣ) : ℂ) • Q.torusEvaluationDual w := by
      intro z w hz
      apply LinearMap.ext
      intro v
      rw [LinearMap.smul_apply, smul_eq_mul, Q.torusEvaluationDual_apply,
        Q.torusEvaluationDual_apply]
      have h : Q.torusEvaluation (((⟨z * w⁻¹, hz⟩ : Q.subgroup) : T̃) * w) v =
          ((Q.character ⟨z * w⁻¹, hz⟩ : ℂˣ) : ℂ) * Q.torusEvaluation w v :=
        Q.torusEvaluation_mul_left ⟨z * w⁻¹, hz⟩ w v
      rwa [Subgroup.coe_mk, inv_mul_cancel_right] at h
    have hclass : ∀ z w : T̃, kpTameClass σ c z = kpTameClass σ c w → z * w⁻¹ ∈ Q.subgroup := by
      intro z w h
      rw [kpTameClass_eq_iff, ← hTQ] at h
      have h' := Q.subgroup.inv_mem h
      rw [mul_inv_rev, inv_inv] at h'
      exact (Q.subgroup_normal).mem_comm h'
    by_cases hb1 : kpTameClass σ c b = kpTameClass σ c x
    · have hz := hclass b x hb1
      refine ⟨((Q.character ⟨_, hz⟩ : ℂˣ) : ℂ), ?_, ?_⟩ <;>
        rw [hmul b x hz, map_smul, LinearMap.smul_apply, smul_eq_mul]
    · by_cases hb2 : kpTameClass σ c b = simpleSwap i • kpTameClass σ c x
      · let b₂ := kpSimplePartner σ i hg ((kpSurvivingShellIndex n e : ℕ) : ℤ) x
        have hb₂ : kpTameClass σ c b₂ = simpleSwap i • kpTameClass σ c x :=
          kpTameClass_kpSimplePartner i hg c x he.symm
        have hz := hclass b b₂ (hb2.trans hb₂.symm)
        have hpartner := kpWhittakerTranspose_simple_torusEvaluation_kpSimplePartner hn P i hg hζ hH
          ψ μF hμF hnull I hI x c hA hσ hn1 hP hJ hψ0 hy hψy he.symm hnfix μ
        set κ : ℂ := (LocalField.residueCardinality F : ℂ)⁻¹ *
            gaussSum (kpSimpleResidueCharacter ε hn i hg hn1 H hA x ϖ₀)
              (residueAddChar ψ.complex hψ0) *
            ((ε.val (H ϖ₀ (ϖ₀ ^ (-(((kpSurvivingShellIndex n e : ℕ) : ℤ) + 1)))) : ℂˣ) : ℂ)
        refine ⟨((Q.character ⟨_, hz⟩ : ℂˣ) : ℂ) * κ, ?_, ?_⟩
        · rw [hmul b b₂ hz, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_assoc]
          congr 1
          exact hpartner (P.torusDelta hn x)
        · rw [hmul b b₂ hz, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_assoc]
          congr 1
          exact hpartner (P.torusDelta hn x')
      · refine ⟨0, ?_, ?_⟩
        · rw [zero_mul]
          refine kpWhittakerTranspose_simple_torusEvaluation_torusDelta_eq_zero hn P i hg hζ hH ψ μF
            hμF hnull I hI c hA hσ hn1 hP hJ hψ0 hy hψy hT b x (fun h => hb1 h.symm) ?_ μ
          intro h
          apply hb2
          rw [h, hss]
        · rw [zero_mul]
          refine kpWhittakerTranspose_simple_torusEvaluation_torusDelta_eq_zero hn P i hg hζ hH ψ μF
            hμF hnull I hI c hA hσ hn1 hP hJ hψ0 hy hψy hT b x' ?_ ?_ μ
          · rw [hx']; exact fun h => hb2 h.symm
          · rw [hx']
            intro h
            apply hb1
            have h' := congrArg (simpleSwap i • ·) h
            simp only [hss] at h'
            exact h'.symm
  choose t ht using key
  have : Q.subgroup.FiniteIndex := Q.subgroup_finiteIndex hn
  let : Fintype (T̃ ⧸ Q.subgroup) := Subgroup.fintypeQuotientOfFiniteIndex
  have hsum : ∀ z : T̃, (∀ b, T (Q.torusEvaluationDual b) (P.torusDelta hn z) =
      t b * T (Q.torusEvaluationDual x) (P.torusDelta hn z)) →
      T m (P.torusDelta hn z) = (∑ q : T̃ ⧸ Q.subgroup,
        m (Q.torusDelta hn q.out) * t q.out) * T (Q.torusEvaluationDual x) (P.torusDelta hn z) := by
    intro z hz
    conv_lhs => rw [Q.eq_sum_torusEvaluationDual hn m]
    rw [_root_.map_sum, LinearMap.sum_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hz, mul_assoc]
  have h1 := hsum x fun b => (ht b).1
  have h2 := hsum x' fun b => (ht b).2
  change T m (P.torusDelta hn x) = 0 ↔ T m (P.torusDelta hn x') = 0
  rw [h1, h2]
  constructor
  · intro h
    rw [(mul_eq_zero.mp h).resolve_right hR₁, zero_mul]
  · intro h
    rw [(mul_eq_zero.mp h).resolve_right hR₂, zero_mul]

end Range

end Langlands.KazhdanPatterson
