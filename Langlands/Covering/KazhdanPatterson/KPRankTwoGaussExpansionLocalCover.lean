import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussExpansionLocalAlgebra
import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerExtensionProof
import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalizationRootPowerCoroot
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussPrimeResidueSymbol
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussPrimeLocalTerms

/-! # Torus commutators, coroot words and integral levels in the rank-two Weil cover -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPRankTwoGaussExpansion

open KTheory (NumberFieldPlace placeCompletion SteinbergSymbol)
open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open Langlands.Geometry.Building.GeneralLinearParahoric (transvectionUnit coe_transvectionUnit)
open GroupScheme.GeneralLinear (diagonalMatrixUnits diagonalMatrixUnits_val)
open Langlands.KazhdanPatterson.KPRankTwoWhittakerExtension (levelNormalized_diagonal_ratio
  torusCommutatorPairing_two_zero diagonalMatrixUnits_eq_diagonalUnits)
open scoped commutatorElement

attribute [local instance] trivialCoefficientAction

universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty)
  (hc : ∀ v : NumberFieldPlace K, (typeASteinbergProjection 2 (placeCompletion K v)).ker ≤
    Subgroup.center (TypeASteinbergGroup 2 (placeCompletion K v)))
  (ρ : ∀ v : NumberFieldPlace K,
    (typeASteinbergProjection 2 (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : NumberFieldPlace K, Subgroup (Matrix.SpecialLinearGroup (Fin 3) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear 3 (kpNumberFieldIntegralRings v))
  (s : ∀ v : NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ (v : NumberFieldPlace K) (α : TypeARoot 3) (a b : (placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)

local notation "D" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs
local notation "H" => WeilHilbertSymbol.kpNumberFieldPlacePairing hζ

theorem degree_ne_zero (v : NumberFieldPlace K) : (n : placeCompletion K v) ≠ 0 := by
  intro h
  have hn : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  apply hn
  apply (algebraMap K (placeCompletion K v)).injective
  rw [map_natCast, map_zero, h]

omit [NumberField K] [NeZero n] in
theorem coefficient_pow (a : rootsOfUnity n K) : a ^ n = 1 :=
  Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)

theorem pairing_swap (v : NumberFieldPlace K) (a b : (placeCompletion K v)ˣ) :
    H v b a = (H v a b)⁻¹ := by
  rw [WeilHilbertSymbol.kpNumberFieldPlacePairing_apply,
    WeilHilbertSymbol.kpNumberFieldPlacePairing_apply, SteinbergSymbol.swap]

include hcoeff in
/-- The commutator of two elements over diagonal matrices in the Weil cover with `c = 0`. -/
theorem torus_commutator (v : NumberFieldPlace K) {x y : ((D).localCocycle v).Extension}
    {t w : Fin 2 → (placeCompletion K v)ˣ}
    (hx : projection ((D).localCocycle v) x = diagonalMatrixUnits (placeCompletion K v) t)
    (hy : projection ((D).localCocycle v) y = diagonalMatrixUnits (placeCompletion K v) w) :
    ⁅x, y⁆ = inl ((D).localCocycle v) (H v (t 0) (w 1) / H v (w 0) (t 1)) := by
  have hxr : x.right = GeneralLinear.Iwasawa.diagonalUnits t :=
    hx.trans (diagonalMatrixUnits_eq_diagonalUnits t)
  have hyr : y.right = GeneralLinear.Iwasawa.diagonalUnits w :=
    hy.trans (diagonalMatrixUnits_eq_diagonalUnits w)
  have hcomm : Commute x.right y.right := by
    rw [hxr, hyr]
    exact (Commute.all t w).map _
  rw [CentralTwoCocycle.commutator_of_commute _ x y hcomm]
  congr 1
  have hskew (a b : (placeCompletion K v)ˣ) : H v b a = (H v a b)⁻¹ := pairing_swap hζ v a b
  rw [hxr, hyr]
  refine (levelNormalized_diagonal_ratio (hc v) (ρ v) (s v) n (degree_ne_zero v)
    coefficient_pow (H v) 0 (fun i a b => hcoeff v (TypeARoot.simple i) a b) hskew t w).trans ?_
  rw [torusCommutatorPairing_two_zero]

/-- The canonical coroot word at a place. -/
abbrev coroot (v : NumberFieldPlace K) (a : (placeCompletion K v)ˣ) :
    ((D).localCocycle v).Extension :=
  kpLocalCorootLift ((D).localCocycle v) n fin2_zero_ne_one a

include hcoeff in
/-- The defect of the canonical coroot words is the inverse pairing. -/
theorem coroot_defect (v : NumberFieldPlace K) (a b : (placeCompletion K v)ˣ) :
    coroot hζ hc ρ hJ s hs v a * coroot hζ hc ρ hJ s hs v b *
        (coroot hζ hc ρ hJ s hs v (a * b))⁻¹ =
      inl ((D).localCocycle v) (H v a b)⁻¹ := by
  have h := kpLevelNormalizedCorootLift_defect (hc v) (ρ v) (s v) (H v) 0 (degree_ne_zero v)
    coefficient_pow fin2_zero_ne_one a b
  exact h.trans (congrArg _ (hcoeff v _ a b))

include hcoeff in
theorem coroot_mul (v : NumberFieldPlace K) (a b : (placeCompletion K v)ˣ) :
    coroot hζ hc ρ hJ s hs v (a * b) =
      inl ((D).localCocycle v) (H v a b) * (coroot hζ hc ρ hJ s hs v a *
        coroot hζ hc ρ hJ s hs v b) := by
  have h := coroot_defect hζ hc ρ hJ s hs hcoeff v a b
  rw [mul_inv_eq_iff_eq_mul] at h
  rw [h, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]

include hcoeff in
/-- `W(-c) W(1)` is the coroot word at `c` up to the central symbol `H(-1, c)`. -/
theorem diagLift_eq (v : NumberFieldPlace K) (c : (placeCompletion K v)ˣ) :
    diagLift ((D).localCocycle v) n c =
      inl ((D).localCocycle v) (H v (-1) c) * coroot hζ hc ρ hJ s hs v c := by
  set τ := (D).localCocycle v
  have hn : (n : placeCompletion K v) ≠ 0 := degree_ne_zero v
  have hA : ∀ a : rootsOfUnity n K, a ^ n = 1 := coefficient_pow
  set W := weylWord τ n
  have hW1 : W 1 = (W (-1))⁻¹ :=
    eq_inv_of_mul_eq_one_left (weylWord_one_mul_neg_one τ n hn hA)
  have hdl : diagLift τ n c = coroot hζ hc ρ hJ s hs v (-c) *
      (coroot hζ hc ρ hJ s hs v (-1))⁻¹ := by
    change W (-c) * W 1 = (W (-c) * W (-1)) * (W (-1) * W (-1))⁻¹
    rw [hW1]; group
  have hneg : coroot hζ hc ρ hJ s hs v (-c) =
      inl τ (H v (-1) c) * (coroot hζ hc ρ hJ s hs v (-1) * coroot hζ hc ρ hJ s hs v c) := by
    rw [← coroot_mul hζ hc ρ hJ s hs hcoeff v (-1) c, neg_one_mul]
  have hcomm : ⁅coroot hζ hc ρ hJ s hs v (-1), coroot hζ hc ρ hJ s hs v c⁆ = 1 := by
    rw [torus_commutator hζ hc ρ hJ s hs hcoeff v (projection_coroot τ n hn hA (-1))
      (projection_coroot τ n hn hA c)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, inv_neg,
      inv_one]
    rw [pairing_swap hζ v (-1) c, map_inv, div_self', map_one]
  rw [hdl, hneg]
  have h2 : coroot hζ hc ρ hJ s hs v (-1) * coroot hζ hc ρ hJ s hs v c *
      (coroot hζ hc ρ hJ s hs v (-1))⁻¹ = coroot hζ hc ρ hJ s hs v c := by
    have := hcomm
    rw [commutatorElement_def] at this
    exact mul_inv_eq_one.mp this
  rw [mul_assoc, h2]

include hcoeff in
/-- On an `n`-th power `W(-aⁿ) W(1)` is the root power element of the coroot word at `a`. -/
theorem diagLift_pow (v : NumberFieldPlace K) (a : (placeCompletion K v)ˣ)
    {y : ((D).localCocycle v).Extension}
    (hy : y.right = GeneralLinear.Iwasawa.diagonalUnits (Pi.mulSingle 0 (-1))) :
    diagLift ((D).localCocycle v) n (a ^ n) =
      coroot hζ hc ρ hJ s hs v a ^ n * ⁅coroot hζ hc ρ hJ s hs v a, y⁆ ^ n.choose 2 := by
  rw [diagLift_eq hζ hc ρ hJ s hs hcoeff v, map_pow (H v (-1)), coefficient_pow, map_one,
    one_mul]
  exact (WeilHilbertSymbol.kpLocalCorootLift_rootPower hζ 0 hc ρ hJ s hs hcoeff v
    fin2_zero_ne_one a hy).symm


section Nondegenerate

open Langlands.Global (FinitePlace)
open IsDedekindDomain
open Langlands.ClassFieldTheory.Global (exponentMod unitsExponent localUnits valued_units)
open KPRankTwoWhittakerExtension (unitsComparison_units_map unitsComparison_mem_finitePlaceUnits)

include hζ in
/-- At a tame finite place, an element pairing trivially with every local unit has valuation
exponent divisible by `n`. -/
theorem mem_exponentMod_ker_of_pairing {v : FinitePlace K}
    (hv : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n) (t : (placeCompletion K (.inl v))ˣ)
    (ht : ∀ a : Kˣ, v.valuation K (a : K) = 1 →
      H (.inl v) (KPRankTwoGaussFactor.mapPlaceUnit (.inl v) a) t = 1) :
    Units.map (finitePlaceCompletionRingEquiv v).toMonoidHom t ∈ (exponentMod v n).ker := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer K
  have hπ0 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact WithZero.zero_ne_coe hπ
  obtain ⟨a, ha1, ha⟩ :=
    KPRankTwoGaussPrime.exists_localPairing_pow_eq_one_imp_dvd hζ v hv (Units.mk0 π hπ0) hπ
  set b := KPRankTwoGaussFactor.mapPlaceUnit (.inl v) a
  have hb : b ∈ KTheory.finitePlaceUnits v :=
    KPRankTwoGaussPrime.mapPlaceUnit_mem_finitePlaceUnits v ha1
  set e := Units.map (finitePlaceCompletionRingEquiv v).toMonoidHom
  let ord : (placeCompletion K (.inl v))ˣ →* Multiplicative ℤ := (unitsExponent v).comp e
  set m : ℤ := Multiplicative.toAdd (ord t)
  set p := KPRankTwoGaussFactor.mapPlaceUnit (.inl v) (Units.mk0 π hπ0)
  have hpe : Multiplicative.toAdd (ord p) = -1 := by
    apply WithZero.exp_injective
    change WithZero.exp (Multiplicative.toAdd (unitsExponent v (e p))) = _
    rw [← valued_units]
    change Valued.v (finitePlaceCompletionRingEquiv v (algebraMap K _ π)) = _
    rw [finitePlaceCompletionRingEquiv_toCompletion, NumberField.FinitePlace.embedding_apply,
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation', hπ]
  set w := t * p ^ m
  have hw : e w ∈ localUnits v := by
    rw [localUnits, MonoidHom.mem_ker]
    change ord w = 1
    apply Multiplicative.toAdd.injective
    simp only [w, map_mul, map_zpow, toAdd_mul, toAdd_zpow, hpe, toAdd_one, smul_eq_mul]
    ring
  have hwu : w ∈ KTheory.finitePlaceUnits v := by
    have h := unitsComparison_mem_finitePlaceUnits v (e w) hw
    rwa [show (finitePlaceCompletionUnitsContinuousMulEquiv v).symm (e w) = w from
      unitsComparison_units_map v w] at h
  have htw : t = w * p ^ (-m) := by
    simp only [w, mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
  have hbw : H (.inl v) b w = 1 := by
    rw [WeilHilbertSymbol.kpNumberFieldPlacePairing_apply]
    exact KTheory.finitePlaceSteinbergSymbol_units v hζ hv hwu hb
  have hbt := ht a ha1
  rw [htw, map_mul, map_zpow, hbw, one_mul] at hbt
  have hpb : (KPRankTwoGaussPrime.localPairing hζ v (Units.mk0 π hπ0) a) ^ m = 1 := by
    have hswap : H (.inl v) b p = (KPRankTwoGaussPrime.localPairing hζ v (Units.mk0 π hπ0) a)⁻¹ :=
      pairing_swap hζ (.inl v) p b
    rw [hswap, inv_zpow', neg_neg] at hbt
    exact hbt
  have hnat : (KPRankTwoGaussPrime.localPairing hζ v (Units.mk0 π hπ0) a) ^ m.natAbs = 1 := by
    rcases Int.natAbs_eq m with h | h
    · rw [h, zpow_natCast] at hpb
      exact hpb
    · rw [h, zpow_neg, zpow_natCast, inv_eq_one] at hpb
      exact hpb
  have hdvd := ha m.natAbs hnat
  rw [MonoidHom.mem_ker]
  change Multiplicative.ofAdd ((m : ZMod n)) = 1
  rw [(ZMod.intCast_zmod_eq_zero_iff_dvd m n).mpr (Int.ofNat_dvd_left.mpr hdvd), ofAdd_zero]

omit [NeZero n] in
/-- The valuation exponent of a field element of valuation one is zero. -/
theorem mapPlaceUnit_mem_exponentMod_ker {v : FinitePlace K} {a : Kˣ}
    (ha : v.valuation K (a : K) = 1) :
    Units.map (finitePlaceCompletionRingEquiv v).toMonoidHom
      (KPRankTwoGaussFactor.mapPlaceUnit (.inl v) a) ∈ (exponentMod v n).ker := by
  have h1 : unitsExponent v (Units.map (finitePlaceCompletionRingEquiv v).toMonoidHom
      (KPRankTwoGaussFactor.mapPlaceUnit (.inl v) a)) = 1 := by
    apply Multiplicative.toAdd.injective
    apply WithZero.exp_injective
    rw [← valued_units]
    change Valued.v (finitePlaceCompletionRingEquiv v (algebraMap K _ (a : K))) = _
    rw [finitePlaceCompletionRingEquiv_toCompletion, NumberField.FinitePlace.embedding_apply,
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation', ha, toAdd_one, WithZero.exp_zero]
  rw [MonoidHom.mem_ker]
  change (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod n))) (unitsExponent v _) = 1
  rw [h1, map_one]

theorem mapPlaceUnit_mem_units {v : FinitePlace K} {a : Kˣ} (ha : v.valuation K (a : K) = 1) :
    KPRankTwoGaussFactor.mapPlaceUnit (.inl v) a ∈
      (kpNumberFieldIntegralRings (.inl v)).toSubmonoid.units := by
  have hb0 := KPRankTwoGaussPrime.mapPlaceUnit_mem_finitePlaceUnits v ha
  have hb := (KTheory.mem_finitePlaceUnits_iff (v := v)
    (KPRankTwoGaussFactor.mapPlaceUnit (.inl v) a)).mp hb0
  refine ⟨(mem_kpNumberFieldIntegralRings_iff_norm v _).mpr hb.le, ?_⟩
  have ha' : v.valuation K ((a⁻¹ : Kˣ) : K) = 1 := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, ha, inv_one]
  have hb' := (KTheory.mem_finitePlaceUnits_iff (v := v)
    (KPRankTwoGaussFactor.mapPlaceUnit (.inl v) a⁻¹)).mp
      (KPRankTwoGaussPrime.mapPlaceUnit_mem_finitePlaceUnits v ha')
  show (((KPRankTwoGaussFactor.mapPlaceUnit (.inl v) a)⁻¹ :
    (placeCompletion K (.inl v))ˣ) : placeCompletion K (.inl v)) ∈
      kpNumberFieldIntegralRings (.inl v)
  rw [← map_inv]
  exact (mem_kpNumberFieldIntegralRings_iff_norm v _).mpr hb'.le

end Nondegenerate

end Langlands.KazhdanPatterson.KPRankTwoGaussExpansion
