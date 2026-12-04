import Langlands.Covering.KazhdanPatterson.KPRankOneResidueExpansion
import Langlands.Covering.KazhdanPatterson.KPFiniteBlockComparisons

/-! # Kazhdan–Patterson Lemma I.2.5: the rank-one identity at a trivial root character -/

noncomputable section

namespace Langlands.KazhdanPatterson

open MeasureTheory
open GeneralLinear (BlockShape permutation)
open GeneralLinear.BlockShape (singletons)
open GeneralLinear.Iwasawa (IsUniformizingElement diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection)
open GroupTheory (IsMaximalCommutative isMaximalCommutative_iff_centralizer_eq)
open Induction (LeftQuotient quotientMap)

attribute [local instance] trivialCoefficientAction

universe u

section Averaging

variable {G : Type*} [Group G]

/-- If a complex character is trivial on `L` but not on `G`, its sum over the canonical
    representatives of `L \ G` vanishes. -/
theorem sum_character_leftQuotient_eq_zero (L : Subgroup G) [Fintype (LeftQuotient L)]
    (χ : G →* ℂˣ) (hL : ∀ l ∈ L, χ l = 1) {y₀ : G} (hy₀ : χ y₀ ≠ 1) :
    ∑ q : LeftQuotient L, (χ q.out : ℂ) = 0 := by
  let e : LeftQuotient L ≃ LeftQuotient L :=
    { toFun := Induction.quotientRight L y₀
      invFun := Induction.quotientRight L y₀⁻¹
      left_inv := fun q => by
        obtain ⟨x, rfl⟩ := Quotient.exists_rep q
        change Induction.quotientMap L (x * y₀ * y₀⁻¹) = Induction.quotientMap L x
        rw [mul_inv_cancel_right]
      right_inv := fun q => by
        obtain ⟨x, rfl⟩ := Quotient.exists_rep q
        change Induction.quotientMap L (x * y₀⁻¹ * y₀) = Induction.quotientMap L x
        rw [inv_mul_cancel_right] }
  have hval (q : LeftQuotient L) : (χ (e q).out : ℂ) = χ y₀ * χ q.out := by
    have h : quotientMap L (e q).out = quotientMap L (q.out * y₀) := by
      rw [show quotientMap L (e q).out = e q from Quotient.out_eq (e q)]
      change Induction.quotientRight L y₀ q = Induction.quotientRight L y₀ (quotientMap L q.out)
      rw [show quotientMap L q.out = q from Quotient.out_eq q]
    have hrel : q.out * y₀ * ((e q).out)⁻¹ ∈ L :=
      QuotientGroup.rightRel_apply.mp (Quotient.exact h)
    have h1 := hL _ hrel
    rw [map_mul, map_inv, mul_inv_eq_one] at h1
    rw [← h1, map_mul, Units.val_mul, mul_comm]
  have hsum : ∑ q : LeftQuotient L, (χ q.out : ℂ) = χ y₀ * ∑ q : LeftQuotient L, (χ q.out : ℂ) := by
    rw [Finset.mul_sum, ← Equiv.sum_comp e]
    exact Finset.sum_congr rfl fun q _ => hval q
  have h1 : (χ y₀ : ℂ) ≠ 1 := fun h => hy₀ (Units.ext h)
  have h2 : (1 - (χ y₀ : ℂ)) * ∑ q : LeftQuotient L, (χ q.out : ℂ) = 0 := by
    rw [sub_mul, one_mul]
    exact sub_eq_zero.mpr hsum
  exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr h1.symm)

/-- If a complex character of `L` is trivial on the normal subgroup `Z` but not on `L`, its
    sum over the canonical representatives of the finite quotient `L ⧸ Z` vanishes. -/
theorem sum_character_quotient_eq_zero {L : Type*} [Group L] (Z : Subgroup L) [Z.Normal]
    [Fintype (L ⧸ Z)] (χ : L →* ℂˣ) (hZ : ∀ z ∈ Z, χ z = 1) {l₀ : L} (hl₀ : χ l₀ ≠ 1) :
    ∑ q : L ⧸ Z, (χ q.out : ℂ) = 0 := by
  let ψ : L ⧸ Z →* ℂ := QuotientGroup.lift Z ((Units.coeHom ℂ).comp χ) (fun z hz => by
    simp [hZ z hz])
  have hψ (q : L ⧸ Z) : ψ q = χ q.out := by
    conv_lhs => rw [← QuotientGroup.out_eq' q]
    rfl
  have hne : ψ ≠ 1 := by
    intro h
    apply hl₀
    have h' := DFunLike.congr_fun h (QuotientGroup.mk l₀)
    exact Units.ext h'
  rw [← sum_hom_units_eq_zero ψ hne]
  exact Finset.sum_congr rfl fun q _ => (hψ q).symm

/-- The double sum of a character over the representatives `l q` with `l` running over a
    finite quotient `L ⧸ Z` and `q` over `L \ G` is the product of the two cardinalities if
    the character is trivial, and `0` otherwise. -/
theorem sum_sum_character (L : Subgroup G) [Fintype (LeftQuotient L)] (Z : Subgroup L) [Z.Normal]
    [Fintype (L ⧸ Z)] (χ : G →* ℂˣ) (hZ : ∀ z ∈ Z, χ z = 1) [Decidable (∀ y, χ y = 1)] :
    ∑ l : L ⧸ Z, ∑ q : LeftQuotient L, (χ ((l.out : G) * q.out) : ℂ) =
      if ∀ y, χ y = 1 then (Fintype.card (L ⧸ Z) : ℂ) * Fintype.card (LeftQuotient L) else 0 := by
  split_ifs with h
  · simp [h, Finset.card_univ]
  · have hmul : ∀ (l : L ⧸ Z) (q : LeftQuotient L),
        (χ ((l.out : G) * q.out) : ℂ) = (χ (l.out : G) : ℂ) * χ q.out := fun l q => by
      rw [map_mul, Units.val_mul]
    rw [Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun q _ => hmul l q,
      ← Finset.sum_mul_sum]
    push Not at h
    obtain ⟨y₀, hy₀⟩ := h
    by_cases hL : ∀ l ∈ L, χ l = 1
    · rw [sum_character_leftQuotient_eq_zero L χ hL hy₀, mul_zero]
    · push Not at hL
      obtain ⟨l₀, hl₀L, hl₀⟩ := hL
      have h0 : ∑ i : L ⧸ Z, (χ (i.out : G) : ℂ) = 0 :=
        sum_character_quotient_eq_zero Z (χ.comp L.subtype) hZ (l₀ := ⟨l₀, hl₀L⟩) hl₀
      rw [h0, zero_mul]

end Averaging

section CommutatorCharacter

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {s n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (hσ : ∀ t v : Fin (s + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)

local notation "T̃" => leviPreimage (singletons (s + 1)) σ

namespace KPPrincipalSeriesCharacter

/-- The character `y ↦ ε(⟨t_b, t_y⟩)` of the inducing subgroup given by the commutator
    pairing of the diagonal coordinates with those of a fixed element `b` of the covered
    torus. -/
def commutatorCharacter (P : KPPrincipalSeriesCharacter σ D ε) (b : T̃) : P.subgroup →* ℂˣ :=
  ε.val.comp ((torusCommutatorPairing H c (torusUnits σ b)).comp
    ((torusUnits σ).comp P.subgroup.subtype))

theorem commutatorCharacter_apply (P : KPPrincipalSeriesCharacter σ D ε) (b : T̃)
    (y : P.subgroup) :
    P.commutatorCharacter H c b y =
      ε.val (torusCommutatorPairing H c (torusUnits σ b) (torusUnits σ y.val)) := rfl

include hσ in
/-- The commutator character at `y` is trivial exactly when `b` and `y` commute. -/
theorem commutatorCharacter_eq_one_iff (P : KPPrincipalSeriesCharacter σ D ε) (b : T̃)
    (y : P.subgroup) :
    P.commutatorCharacter H c b y = 1 ↔ (b : σ.Extension) * y.val.val = y.val.val * b := by
  have hconj := mul_mul_inv_eq_inl_mul σ H c hσ b y.val
  rw [commutatorCharacter_apply, ← map_one ε.val, ε.property.eq_iff,
    ← (NormalizedTwoCocycle.Extension.inl_injective σ).eq_iff, map_one]
  constructor
  · intro h
    rw [h, one_mul] at hconj
    exact mul_inv_eq_iff_eq_mul.mp hconj
  · intro h
    have h' : (b : σ.Extension) * y.val.val * (b : σ.Extension)⁻¹ = y.val.val := by
      rw [h, mul_inv_cancel_right]
    rw [h'] at hconj
    exact (mul_eq_right.mp hconj.symm)

include hσ in
/-- The commutator character of `b` is trivial exactly when `b` lies in the maximal
    commutative inducing subgroup. -/
theorem commutatorCharacter_eq_one_iff_mem (P : KPPrincipalSeriesCharacter σ D ε) (b : T̃) :
    (∀ y, P.commutatorCharacter H c b y = 1) ↔ b ∈ P.subgroup := by
  have hcent := (isMaximalCommutative_iff_centralizer_eq P.subgroup).mp P.maximal
  constructor
  · intro h
    rw [← hcent, Subgroup.mem_centralizer_iff]
    intro y hy
    have h1 := (P.commutatorCharacter_eq_one_iff H c hσ b ⟨y, hy⟩).mp (h ⟨y, hy⟩)
    exact Subtype.ext h1.symm
  · intro hb y
    rw [P.commutatorCharacter_eq_one_iff H c hσ]
    have hb' : b ∈ Subgroup.centralizer (P.subgroup : Set T̃) := by rw [hcent]; exact hb
    have h1 := Subgroup.mem_centralizer_iff.mp hb' y.val y.property
    exact (congrArg Subtype.val h1).symm

include hσ in
/-- The commutator character is trivial on central elements. -/
theorem commutatorCharacter_center (P : KPPrincipalSeriesCharacter σ D ε) (b : T̃)
    (y : P.subgroup) (hy : y.val ∈ Subgroup.center T̃) : P.commutatorCharacter H c b y = 1 := by
  rw [P.commutatorCharacter_eq_one_iff H c hσ]
  exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hy b)

variable (hn : (n : F) ≠ 0)

include hσ in
/-- Moving an element `y` of the inducing subgroup past `b`: the scalar value at `b y w` is
    `χ_b(y) ω(y) δ^{1/2}(y)` times the scalar value at `b w`. -/
theorem scalarValue_mul_mul (P : KPPrincipalSeriesCharacter σ D ε)
    (f : letI := D.topology; (P.principalSeries hn).obj) (b : T̃) (y : P.subgroup)
    (w : σ.Extension) :
    P.scalarValue hn f ((b : σ.Extension) * y.val.val * w) =
      (P.commutatorCharacter H c b y : ℂ) * (P.character y : ℂ) *
        (((kpTorusHalfModulus σ D hn y.val : NNReal) : ℝ) : ℂ) *
          P.scalarValue hn f ((b : σ.Extension) * w) := by
  let y' : P.subgroup := ⟨b⁻¹⁻¹ * y.val * b⁻¹,
    conj_mem_of_isMaximalCommutative σ P.maximal b⁻¹ y.property⟩
  have hy' : y'.val.val = inl σ (torusCommutatorPairing H c (torusUnits σ b)
      (torusUnits σ y.val)) * y.val.val := by
    change (b⁻¹⁻¹ * y.val * b⁻¹ : T̃).val = _
    rw [inv_inv]
    exact mul_mul_inv_eq_inl_mul σ H c hσ b y.val
  have hω : P.character y' =
      ε.val (torusCommutatorPairing H c (torusUnits σ b) (torusUnits σ y.val)) * P.character y :=
    P.character_eq_coefficient_mul _ hy'
  have hδ : kpTorusHalfModulus σ D hn y'.val = kpTorusHalfModulus σ D hn y.val := by
    change kpTorusHalfModulus σ D hn (b⁻¹⁻¹ * y.val * b⁻¹) = _
    rw [inv_inv, map_mul, map_mul, map_inv, mul_inv_cancel_comm]
  have harg : (b : σ.Extension) * y.val.val * w = y'.val.val * ((b : σ.Extension) * w) := by
    change _ = ((b⁻¹⁻¹ * y.val * b⁻¹ : T̃) : σ.Extension) * _
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, inv_inv]
    group
  have step2 := P.scalarValue_torus_mul hn f y'.val ((b : σ.Extension) * w)
  have step3 := (congrArg (f.val.val ((b : σ.Extension) * w)).val.val (mul_one y'.val).symm).trans
    (P.equivariantFunction_mul (f.val.val ((b : σ.Extension) * w)).val y' 1)
  refine (congrArg (P.scalarValue hn f) harg).trans (step2.trans ?_)
  refine (congrArg₂ (· * ·) (congrArg (fun u : NNRealˣ => (((u : NNReal) : ℝ) : ℂ)) hδ)
    step3).trans ?_
  have key : (P.character y' : ℂ) =
      (ε.val (torusCommutatorPairing H c (torusUnits σ b) (torusUnits σ y.val)) : ℂ) *
        (P.character y : ℂ) := by
    rw [hω, Units.val_mul]
  have alg : ∀ d e o F' : ℂ, d * ((e * o) * F') = e * o * d * F' := fun _ _ _ _ => by ring
  exact (congrArg (fun t : ℂ => (((kpTorusHalfModulus σ D hn y.val : NNReal) : ℝ) : ℂ) *
    (t * (f.val.val ((b : σ.Extension) * w)).val.val 1)) key).trans (alg _ _ _ _)

end KPPrincipalSeriesCharacter

end CommutatorCharacter

section Algebra

/-- Exchange of a triple sum, used for the composition. -/
theorem sum_mul_sum_sum_eq {ι κ τ : Type*} [Fintype ι] [Fintype κ] (R : Finset τ) (a : τ → ℂ)
    (χ : τ → ι → κ → ℂ) (K K' : ℂ) :
    ∑ l, K * ∑ q, K' * ∑ ξ ∈ R, a ξ * χ ξ l q = K * K' * ∑ ξ ∈ R, a ξ * ∑ l, ∑ q, χ ξ l q := by
  simp only [Finset.mul_sum, mul_assoc]
  exact (Finset.sum_congr rfl fun l _ => Finset.sum_comm).trans Finset.sum_comm

end Algebra

section Composition

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {s n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (hσ : ∀ t v : Fin (s + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
  (hn : (n : F) ≠ 0)

local notation "T̃" => leviPreimage (singletons (s + 1)) σ
local notation "absF" => LocalField.residueNormalizedAbsoluteValue F

namespace KPPrincipalSeriesCharacter

/-- The elements of `S ∩ S'` that are central in the covered torus. -/
def centerInter (P Q : KPPrincipalSeriesCharacter σ D ε) :
    Subgroup (Q.subgroup.comap P.subgroup.subtype) :=
  (Subgroup.center T̃).comap (P.subgroup.subtype.comp (Subgroup.subtype _))

instance (P Q : KPPrincipalSeriesCharacter σ D ε) : (P.centerInter Q).Normal := by
  refine ⟨fun z hz g => ?_⟩
  have hz' : (z : P.subgroup).val ∈ Subgroup.center T̃ := hz
  have hc : g * z = z * g :=
    Subtype.ext (Subtype.ext (Subgroup.mem_center_iff.mp hz' (g : P.subgroup).val))
  rw [hc, mul_inv_cancel_right]
  exact hz

include hn in
theorem finite_quotient_centerInter (P Q : KPPrincipalSeriesCharacter σ D ε) :
    Finite (Q.subgroup.comap P.subgroup.subtype ⧸ P.centerInter Q) := by
  have := finite_quotient_center_leviPreimage_singletons σ hn
  have : (Subgroup.center T̃).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : (P.centerInter Q).FiniteIndex := by
    unfold centerInter
    infer_instance
  exact Subgroup.finite_quotient_of_finiteIndex

/-- The half modulus of `γ_ξ γ_x⁻¹` is `|x| / |ξ|`. -/
theorem kpTorusHalfModulus_mul_inv_kpSimpleResidueTorusLift (i : Fin s) {g : σ.Extension}
    (hg : projection σ g = permutation (s + 1) F (simpleSwap i)) (x ξ : Fˣ) :
    absF ξ * ((kpTorusHalfModulus σ D hn (kpSimpleResidueTorusLift σ hn g i hg ξ *
      (kpSimpleResidueTorusLift σ hn g i hg x)⁻¹) : NNReal) : ℝ) = absF x := by
  classical
  have hab := simpleSwap_castSucc_ne_succ i
  have hproj : projection σ (kpSimpleResidueTorusLift σ hn g i hg ξ *
      (kpSimpleResidueTorusLift σ hn g i hg x)⁻¹ : T̃).val =
        diagonalUnits (kpRootDiagonal i.castSucc i.succ (x * ξ⁻¹)) := by
    change projection σ (kpSimpleResidueChangeLift σ g i ξ * (kpSimpleResidueChangeLift σ g i x)⁻¹) = _
    rw [map_mul, map_inv, projection_kpSimpleResidueChangeLift σ hn g i ξ hg,
      projection_kpSimpleResidueChangeLift σ hn g i x hg, ← map_inv, ← map_mul]
    congr 1
    funext k
    rw [Pi.mul_apply, Pi.inv_apply, kpRootDiagonal_apply hab]
    by_cases ha : k = i.castSucc
    · subst ha
      simp only [ite_true]
      rw [inv_neg, inv_inv, neg_mul_neg, mul_comm]
    · by_cases hb : k = i.succ
      · subst hb
        simp only [ha, ite_false, ite_true]
        group
      · simp [ha, hb]
  have hmod := kpTorusModulus_of_kpRootDiagonal σ hn D _ (x * ξ⁻¹) hproj
  rw [kpTorusHalfModulus_val, hmod, NNReal.sqrt_sq]
  have h2 : (((LocalFieldData.ofInstances F).normalizedAbsUnits (x * ξ⁻¹) : NNReal) : ℝ) =
      absF ((x * ξ⁻¹ : Fˣ) : F) := by
    rw [LocalFieldData.normalizedAbsUnits_coe,
      BaseChange.GeneralLinearActual.normalizedAbs_ofInstances]
  rw [h2, Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀]
  have hξ : absF (ξ : F) ≠ 0 := ((LocalField.residueNormalizedAbsoluteValue F).pos ξ.ne_zero).ne'
  field_simp

include hσ in
/-- On `γ_ξ γ_x⁻¹ ∈ S`, the scalar value is `|x| / |ξ| · ω_P(γ_ξ γ_x⁻¹)` times the value at
    the point. -/
theorem residueAbs_mul_scalarValue_of_mem (P : KPPrincipalSeriesCharacter σ D ε)
    (f : letI := D.topology; (P.principalSeries hn).obj) (i : Fin s) {g : σ.Extension}
    (hg : projection σ g = permutation (s + 1) F (simpleSwap i)) (x ξ : Fˣ)
    (h : kpSimpleResidueTorusLift σ hn g i hg ξ * (kpSimpleResidueTorusLift σ hn g i hg x)⁻¹ ∈
      P.subgroup) (z : σ.Extension) :
    (absF ξ : ℂ) * P.scalarValue hn f ((kpSimpleResidueTorusLift σ hn g i hg ξ *
        (kpSimpleResidueTorusLift σ hn g i hg x)⁻¹ : T̃).val * z) =
      (absF x : ℂ) * (P.character ⟨_, h⟩ : ℂ) * P.scalarValue hn f z := by
  have h1 := P.scalarValue_mul_mul H c hσ hn f 1 ⟨_, h⟩ z
  have hχ1 : (P.commutatorCharacter H c 1 ⟨_, h⟩ : ℂ) = 1 := by
    simp only [commutatorCharacter_apply, map_one, MonoidHom.one_apply, Units.val_one]
  have alg : ∀ X e o d Y : ℂ, e = 1 → X = e * o * d * Y → X = o * d * Y := by
    intro X e o d Y he hX
    rw [hX, he, one_mul]
  have h2 := alg _ _ _ _ _ hχ1 h1
  have h1' : P.scalarValue hn f ((kpSimpleResidueTorusLift σ hn g i hg ξ *
      (kpSimpleResidueTorusLift σ hn g i hg x)⁻¹ : T̃).val * z) =
      (P.character ⟨_, h⟩ : ℂ) * (((kpTorusHalfModulus σ D hn (kpSimpleResidueTorusLift σ hn g i hg ξ *
        (kpSimpleResidueTorusLift σ hn g i hg x)⁻¹) : NNReal) : ℝ) : ℂ) * P.scalarValue hn f z :=
    (congrArg (P.scalarValue hn f) (by simp)).trans
      (h2.trans (congrArg (_ * ·) (congrArg (P.scalarValue hn f) (by simp))))
  have hδ := kpTorusHalfModulus_mul_inv_kpSimpleResidueTorusLift (D := D) hn i hg x ξ
  have hδc : (absF ξ : ℂ) * (((kpTorusHalfModulus σ D hn (kpSimpleResidueTorusLift σ hn g i hg ξ *
      (kpSimpleResidueTorusLift σ hn g i hg x)⁻¹) : NNReal) : ℝ) : ℂ) = (absF x : ℂ) := by
    exact_mod_cast hδ
  have alg2 : ∀ a b o d Y : ℂ, a * d = b → a * (o * d * Y) = b * o * Y := by
    intro a b o d Y had
    rw [← had]
    ring
  exact (congrArg ((absF ξ : ℂ) * ·) h1').trans (alg2 _ _ _ _ _ hδc)

open Classical in
include hσ in
/-- **Composition.** If `J` is given by the residue expansion with constant `κ'`, the
    comparison operator for `γ_x` composed with `J` is the scalar
    `C δ^{1/2}(γ_x) κ' |L \ S| |x| Σ_ξ [γ_ξ γ_x⁻¹ ∈ S] ω_P(γ_ξ γ_x⁻¹)`. -/
theorem comparisonIntertwiner_comp (P : KPPrincipalSeriesCharacter σ D ε) (i : Fin s)
    {g : σ.Extension} (hg : projection σ g = permutation (s + 1) F (simpleSwap i))
    [Fintype (LeftQuotient ((P.weylTwist hg).subgroup.comap P.subgroup.subtype))] (x : Fˣ)
    (hx : ∀ l, P.conjDefect (P.weylTwist hg) (kpSimpleResidueTorusLift σ hn g i hg x) l = 1)
    (C κ' : ℂ) (R : Finset Fˣ) (J : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg))
    (hJ : letI := D.topology; ∀ (f : (P.principalSeries hn).obj) (z : σ.Extension),
      (P.weylTwist hg).scalarValue hn (J f) z = κ' * ∑ ξ ∈ R, (absF ξ : ℂ) *
        P.scalarValue hn f ((kpSimpleResidueTorusLift σ hn g i hg ξ).val * z)) :
    letI := D.topology
    (P.comparisonIntertwiner (P.weylTwist hg) (kpSimpleResidueTorusLift σ hn g i hg x) hn hx C).comp J =
      (C * (((kpTorusHalfModulus σ D hn (kpSimpleResidueTorusLift σ hn g i hg x) : NNReal) : ℝ) : ℂ) *
        κ' * (Fintype.card (LeftQuotient ((P.weylTwist hg).subgroup.comap P.subgroup.subtype)) : ℂ) *
        (absF x : ℂ) * ∑ ξ ∈ R, if h : kpSimpleResidueTorusLift σ hn g i hg ξ *
          (kpSimpleResidueTorusLift σ hn g i hg x)⁻¹ ∈ P.subgroup then (P.character ⟨_, h⟩ : ℂ)
            else 0) • Representation.IntertwiningMap.id (P.principalSeries hn).obj.representation := by
  classical
  let _ : TopologicalSpace σ.Extension := D.topology
  let Q := P.weylTwist hg
  let γ := kpSimpleResidueTorusLift σ hn g i hg
  let L := Q.subgroup.comap P.subgroup.subtype
  have := P.finite_quotient_centerInter hn Q
  let _ : Fintype (L ⧸ P.centerInter Q) := Fintype.ofFinite _
  let N := Fintype.card (LeftQuotient L)
  let M := Fintype.card (L ⧸ P.centerInter Q)
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let δγ : ℂ := (((kpTorusHalfModulus σ D hn (γ x) : NNReal) : ℝ) : ℂ)
  let A := P.comparisonIntertwiner Q (γ x) hn hx C
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  apply P.scalarValue_injective hn
  funext z
  let b : Fˣ → T̃ := fun ξ => γ ξ * (γ x)⁻¹
  let a : Fˣ → ℂ := fun ξ => (absF ξ : ℂ) * P.scalarValue hn f ((b ξ).val * z)
  let χ' : Fˣ → (L ⧸ P.centerInter Q) → LeftQuotient L → ℂ := fun ξ l q =>
    (P.commutatorCharacter H c (b ξ) ((l.out : P.subgroup) * q.out) : ℂ)
  -- representatives
  have hrep (l : L ⧸ P.centerInter Q) (q : LeftQuotient L) :
      quotientMap L ((l.out : P.subgroup) * q.out) = q := by
    refine (Quotient.sound ?_).trans (Quotient.out_eq q)
    change QuotientGroup.rightRel L _ _
    rw [QuotientGroup.rightRel_apply]
    have hmem : ((l.out : P.subgroup))⁻¹ ∈ L := inv_mem l.out.property
    convert hmem using 1
    group
  -- the comparison formula, one representative system for each `l`
  have hA (l : L ⧸ P.centerInter Q) := P.scalarValue_comparisonIntertwiner Q (γ x) hn hx C
    (fun q => (l.out : P.subgroup) * q.out) (hrep l) (J f) z
  -- each summand
  have hterm (y : P.subgroup) :
      ((P.character y : ℂ) * (((kpTorusHalfModulus σ D hn y.val : NNReal) : ℝ) : ℂ))⁻¹ *
          Q.scalarValue hn (J f) ((γ x).val⁻¹ * y.val.val * z) =
        κ' * ∑ ξ ∈ R, a ξ * (P.commutatorCharacter H c (b ξ) y : ℂ) := by
    refine (congrArg (_ * ·) (hJ f _)).trans ?_
    have alg3 : ∀ (K κ : ℂ) (u v : Fˣ → ℂ), (∀ ξ, K * (κ * u ξ) = κ * v ξ) →
        K * (κ * ∑ ξ ∈ R, u ξ) = κ * ∑ ξ ∈ R, v ξ := by
      intro K κ u v huv
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ξ _ => huv ξ
    refine alg3 _ _ _ _ fun ξ => ?_
    have hmm := P.scalarValue_mul_mul H c hσ hn f (b ξ) y z
    have harg : (γ ξ).val * ((γ x).val⁻¹ * y.val.val * z) = (b ξ).val * y.val.val * z := by
      change _ = (γ ξ * (γ x)⁻¹ : T̃).val * y.val.val * z
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      group
    have hval := (congrArg (P.scalarValue hn f) harg).trans hmm
    have hω := (P.character y).ne_zero
    have hδ : (((kpTorusHalfModulus σ D hn y.val : NNReal) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (kpTorusHalfModulus σ D hn y.val).ne_zero
    have alg4 : ∀ (κ t P' χ o d B : ℂ), o ≠ 0 → d ≠ 0 → P' = χ * o * d * B →
        (o * d)⁻¹ * (κ * (t * P')) = κ * (t * B * χ) := by
      intro κ t P' χ o d B ho hd hP
      rw [hP]
      field_simp
    exact alg4 _ _ _ _ _ _ _ hω hδ hval
  -- the character sums
  have hsum (ξ : Fˣ) : ∑ l, ∑ q, χ' ξ l q =
      if b ξ ∈ P.subgroup then (M : ℂ) * N else 0 := by
    have h := sum_sum_character (G := P.subgroup) L (P.centerInter Q)
      (P.commutatorCharacter H c (b ξ))
      (fun z hz => P.commutatorCharacter_center H c hσ (b ξ) _ hz)
    refine h.trans ?_
    by_cases hb : b ξ ∈ P.subgroup
    · rw [ite_eq_left ((P.commutatorCharacter_eq_one_iff_mem H c hσ (b ξ)).mpr hb),
        ite_eq_left hb]
    · rw [ite_eq_right (mt (P.commutatorCharacter_eq_one_iff_mem H c hσ (b ξ)).mp hb),
        ite_eq_right hb]
  -- assemble
  have hmain : (M : ℂ) * P.scalarValue hn (A (J f)) z =
      C * δγ * κ' * ∑ ξ ∈ R, a ξ * (if b ξ ∈ P.subgroup then (M : ℂ) * N else 0) := by
    have h1 : ∀ X : ℂ, (M : ℂ) * X = ∑ l : L ⧸ P.centerInter Q, X := fun X => by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    refine (h1 _).trans ?_
    refine (Finset.sum_congr rfl fun l _ => hA l).trans ?_
    refine (Finset.sum_congr rfl fun l _ => congrArg (C * δγ * ·)
      (Finset.sum_congr rfl fun q _ => hterm ((l.out : P.subgroup) * q.out))).trans ?_
    refine (sum_mul_sum_sum_eq R a χ' (C * δγ) κ').trans ?_
    exact congrArg (C * δγ * κ' * ·) (Finset.sum_congr rfl fun ξ _ => congrArg (a ξ * ·) (hsum ξ))
  have hfinal : C * δγ * κ' * ∑ ξ ∈ R, a ξ * (if b ξ ∈ P.subgroup then (M : ℂ) * N else 0) =
      (M : ℂ) * ((C * δγ * κ' * (N : ℂ) * (absF x : ℂ) * ∑ ξ ∈ R,
        if h : b ξ ∈ P.subgroup then (P.character ⟨_, h⟩ : ℂ) else 0) *
          P.scalarValue hn f z) := by
    have hξ (ξ : Fˣ) : a ξ * (if b ξ ∈ P.subgroup then (M : ℂ) * N else 0) =
        (if h : b ξ ∈ P.subgroup then (P.character ⟨_, h⟩ : ℂ) else 0) *
          ((absF x : ℂ) * P.scalarValue hn f z * M * N) := by
      by_cases hb : b ξ ∈ P.subgroup
      · rw [ite_eq_left hb, dite_eq_left hb]
        have hv := P.residueAbs_mul_scalarValue_of_mem H c hσ hn f i hg x ξ hb z
        have alg6 : ∀ (av ax o v M' N' : ℂ), av = ax * o * v →
            av * (M' * N') = o * (ax * v * M' * N') := by
          intro av ax o v M' N' h
          rw [h]
          ring
        exact alg6 _ _ _ _ _ _ hv
      · rw [ite_eq_right hb, dite_eq_right hb, mul_zero, zero_mul]
    have alg5 : ∀ (C' X Y M' N' : ℂ) (w e d : Fˣ → ℂ),
        (∀ ξ, w ξ * e ξ = d ξ * (X * Y * M' * N')) →
          C' * ∑ ξ ∈ R, w ξ * e ξ = M' * ((C' * N' * X * ∑ ξ ∈ R, d ξ) * Y) := by
      intro C' X Y M' N' w e d h
      rw [Finset.sum_congr rfl fun ξ _ => h ξ, ← Finset.sum_mul]
      ring
    exact alg5 _ _ _ _ _ _ _ _ hξ
  refine mul_left_cancel₀ hM0 (hmain.trans (hfinal.trans ?_))
  rfl

end KPPrincipalSeriesCharacter

end Composition

section Assembly

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

local notation "absF" => LocalField.residueNormalizedAbsoluteValue F

/-- The inverse Tate factor of the absolute value character is `1 - |ϖ|`. -/
theorem kpInverseTateFactor_kpAbsoluteValueCharacter (ϖ : Fˣ) :
    kpInverseTateFactor ϖ (kpAbsoluteValueCharacter F) = 1 - (absF ϖ : ℂ) := by
  classical
  have hu : ∀ a ∈ FML.unitGroup F, kpAbsoluteValueCharacter F a = 1 := fun a ha => by
    apply Units.ext
    rw [kpAbsoluteValueCharacter_apply, Units.val_one,
      LocalField.residueNormalizedAbsoluteValue_unit F a ha]
    simp
  unfold kpInverseTateFactor
  rw [ite_eq_left hu, kpAbsoluteValueCharacter_apply]

/-- The constant `d κ` of Lemma I.2.5 is the measure of the `n`-th powers of integral units. -/
theorem measureReal_unitPowerSet_eq_mul {n : ℕ} (hn : (n : F) ≠ 0)
    (hμn : Nat.card (rootsOfUnity n F) = n) {ϖ : Fˣ}
    (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ) :
    letI : MeasurableSpace F := borel F
    ∀ (μF : Measure F), μF.IsAddHaarMeasure →
      (μF.real (unitPowerSet F n) : ℂ) =
        kpInverseTateFactor ϖ (kpAbsoluteValueCharacter F) *
          (((μF (FML.ringOfIntegers F : Set F)).toReal : ℂ) * (n : ℂ)⁻¹ * (absF (n : F) : ℂ)) := by
  intro μF hμF
  let _ : MeasurableSpace F := borel F
  have _ : BorelSpace F := ⟨rfl⟩
  have hn0 : (n : ℂ) ≠ 0 := by
    have : n ≠ 0 := by
      rintro rfl
      exact hn Nat.cast_zero
    exact_mod_cast this
  rw [measureReal_unitPowerSet hϖ μF hn hμn, kpInverseTateFactor_kpAbsoluteValueCharacter,
    measureReal_def]
  push_cast
  field_simp

variable {s n : ℕ} (σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t v : Fin (s + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)

/-- **Lemma I.2.5 at a fixed cover.** For a pairing that is skew, has the `n`-th powers as
    radical, and a field with `n` distinct `n`-th roots of unity, the rank-one identity holds
    for every genuine inducing datum with trivial simple root power character. -/
theorem kpRankOneIdentityResidueAtCover (hskew : ∀ a b, H b a = (H a b)⁻¹)
    (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ u : Fˣ, u ^ n = a)
    (hμn : Nat.card (rootsOfUnity n F) = n) :
    KPRankOneIdentityResidueAtCover σ D hn H c hA hσ := by
  intro ε P i g hg hχ Q L T γ
  refine ⟨centralCharacter_weylTwist_simpleSwap H c hA hσ hn hskew hrad P i hg hχ, ?_⟩
  have hfin := finite_leftQuotient_comap hn P Q
  let fin : Fintype (LeftQuotient L) := Fintype.ofFinite _
  obtain ⟨x, hx⟩ := exists_conjDefect_eq_one H c hA hσ hn hskew hrad P i hg hχ
  refine ⟨fin, x, fun A₀ hA₀ => ?_⟩
  have _ : Nonempty (LeftQuotient L) := ⟨quotientMap L 1⟩
  have hN0 : (Fintype.card (LeftQuotient L) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hδ0 : (((kpTorusHalfModulus σ D hn (γ x) : NNReal) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (kpTorusHalfModulus σ D hn (γ x)).ne_zero
  have hx0 : (absF x : ℂ) ≠ 0 := by
    exact_mod_cast ((LocalField.residueNormalizedAbsoluteValue F).pos x.ne_zero).ne'
  let C : ℂ := (A₀ : ℂ) / (Fintype.card (LeftQuotient L) : ℂ) * (absF x : ℂ)⁻¹ *
    ((((kpTorusHalfModulus σ D hn (γ x) : NNReal) : ℝ) : ℂ))⁻¹
  have hCδ : C * (((kpTorusHalfModulus σ D hn (γ x) : NNReal) : ℝ) : ℂ) =
      (A₀ : ℂ) / (Fintype.card (LeftQuotient L) : ℂ) * (absF x : ℂ)⁻¹ := by
    simp only [C]
    field_simp
  refine ⟨P.comparisonIntertwiner Q (γ x) hn hx C, ?_, ?_⟩
  · intro rep hrep f z
    exact (P.scalarValue_comparisonIntertwiner Q (γ x) hn hx C rep hrep f z).trans
      (congrArg (fun t => t * _) hCδ)
  · intro R hR ϖ hϖ μF hμF μ hμ J hJ m d κ
    have hres := scalarValue_regularizedIntertwiner_simpleSwap hn hϖ H c hA hσ P i hg hχ R hR
      μF hμF μ hμ J hJ
    have hscalar : (μF.real (unitPowerSet F n) : ℂ) = d * κ :=
      (measureReal_unitPowerSet_eq_mul hn hμn hϖ μF hμF).trans (by simp only [d, κ, m])
    have hJf : ∀ (f : (P.principalSeries hn).obj) (z : σ.Extension),
        Q.scalarValue hn (J f) z = d * κ * ∑ ξ ∈ R, (absF ξ : ℂ) *
          P.scalarValue hn f ((γ ξ).val * z) := fun f z =>
      (hres f z).trans (congrArg (fun t => t * _) hscalar)
    refine ⟨hJf, ?_⟩
    refine (P.comparisonIntertwiner_comp H c hσ hn i hg x hx C (d * κ) R J hJf).trans ?_
    refine congrArg (fun t : ℂ => t • _) ?_
    have alg : ∀ (Cδ dκ N' X A S : ℂ), N' ≠ 0 → X ≠ 0 → Cδ = A / N' * X⁻¹ →
        Cδ * dκ * N' * X * S = dκ * A * S := by
      intro Cδ dκ N' X A S hN' hX h
      rw [h]
      field_simp
    exact alg _ _ _ _ _ _ hN0 hx0 hCδ

end Assembly

/-- **Kazhdan–Patterson, Lemma I.2.5**, with the residue expansion of its proof and the
    corrected scalar of the composition. -/
theorem kpRankOneIdentityResidue : KPRankOneIdentityResidueStatement.{u} := by
  intro F _ _ _ _ s n _ hζ hn H hH c hc ψ hψ hA σ D hσ
  have hμn : Nat.card (rootsOfUnity n F) = n := by
    obtain ⟨ζ, hζ'⟩ := hζ
    exact ((mem_primitiveRoots (NeZero.pos n)).mp hζ').card_rootsOfUnity
  exact kpRankOneIdentityResidueAtCover σ D hn H c hA hσ (kpHilbertPairing_skew hζ H hH)
    (kpHilbertPairing_radical hζ H hH) hμn

end Langlands.KazhdanPatterson
