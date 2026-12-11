import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussExpansionShellSums
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussExpansionLocalIntegral
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussPrimeGlobalSums

/-! # Shell integrals over the diagonal of a modulus as unit sums -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPRankTwoGaussExpansion

open MeasureTheory
open IsDedekindDomain Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.Covering.CentralCover (IsRightInvariantUnder)
open KTheory (NumberFieldPlace placeCompletion)
open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open GroupScheme.GeneralLinear (diagonalMatrixUnits)
open Langlands.Geometry.Building.GeneralLinearParahoric (transvectionUnit)
open GlobalClassFieldTheory.Reciprocity Langlands.Global.HeckeFunctionalEquation
open KPRankTwoGaussPrime
open KPRankTwoGaussFactor (mapPlaceUnit)
open scoped commutatorElement

attribute [local instance] trivialCoefficientAction placeValuativeRel
  placeIsNonarchimedeanLocalField

universe u

variable {K : Type u} [Field K] [NumberField K]

section Character

variable (ψ : AddChar (Adeles K) Circle) (v : Langlands.Global.FinitePlace K)

theorem ringEquiv_algebraMap (a : K) :
    finitePlaceCompletionRingEquiv v (algebraMap K (NumberField.HeightOneSpectrum.adicAbv K v).Completion a) =
      algebraMap K (FiniteCompletion K v) a := by
  rw [finitePlaceCompletionRingEquiv_toCompletion, NumberField.FinitePlace.embedding_apply]
  rfl

/-- The local character at the image of a field element is the phase of the Gauss sums. -/
theorem localAddChar_neg_algebraMap (a : K) :
    localAddChar ψ v (-(algebraMap K (placeCompletion K (.inl v)) a)) = phase ψ v a := by
  rw [localAddChar_apply, ← map_neg, kpAdeleSingle_finite]
  unfold phase
  congr 3
  exact ringEquiv_algebraMap v (-a)

end Character

variable {n : ℕ} [NeZero n]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel
    (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2)
    (rootsOfUnity n K))
  (S : Finset (FinitePlace K)) (L : KPRankTwoWhittakerLevels D S)
  (hB : kpRankTwoWhittakerAdelicTorus D S ≤
    borelPreimage (kpNumberFieldAdelicProjection D))
  (ωStar : kpRankTwoWhittakerAdelicTorus D S →* ℂˣ) (ε : rootsOfUnity n K →* ℂˣ)
  (F : ∀ v : NumberFieldPlace K, (D.localCocycle v).Extension → ℂ)
  (hε : ∀ (a : rootsOfUnity n K)
      (h : inl D.cocycle a ∈ kpRankTwoWhittakerAdelicTorus D S), ωStar ⟨_, h⟩ = ε a)
  (hFtorus : ∀ (v : FinitePlace K) (x g : (D.localCocycle (.inl v)).Extension),
    x ∈ kpRankTwoWhittakerLocalTorus D S (.inl v) →
      F (.inl v) (x * g) = kpRankTwoWhittakerLocalWeight D S hB ωStar (.inl v) x * F (.inl v) g)
  (hFright : ∀ v : FinitePlace K, IsRightInvariantUnder
    (KPRankTwoWhittakerLevels.localLevel D L v) (F (.inl v)))
  (u : ∀ v : FinitePlace K,
    Multiplicative (placeCompletion K (.inl v)) →* (D.localCocycle (.inl v)).Extension)
  (hu : ∀ v x, projection (D.localCocycle (.inl v)) (u v x) =
    transvectionUnit fin2_zero_ne_one (Multiplicative.toAdd x))
  (w₀ : ∀ v : FinitePlace K, (D.localCocycle (.inl v)).Extension)
  (hw₀ : ∀ v, projection (D.localCocycle (.inl v)) (w₀ v) =
    GeneralLinear.permutation 2 (placeCompletion K (.inl v)) Fin.revPerm)
  (hFunip : ∀ v x g, F (.inl v) (u v x * g) = F (.inl v) g)
  (ψ : AddChar (Adeles K) Circle)

open Classical in
include hε hFtorus hFright hu hw₀ hFunip in
/-- **A shell integral over the diagonal of a modulus.** For `c, X ∈ K` of orders `j ≥ 1` and `l`
at `v ∉ S`, the integral over the shell of order `l - j` is the value at `g W(-c) w₀` times the
volume of the lattice of order `l - j + e` times the sum, over representatives `d` of the units
modulo `𝔭^e`, of `ε(κ(d)) ψ_v(-X d / c)`, where `κ(d)` is the commutator of `g` with the lift of
`diag(d⁻¹, 1)`. -/
theorem shell_eq_unitSum (hL : IsTrivialOnKPRankTwoWhittakerLevels D L ωStar)
    {v : FinitePlace K} (hv : v ∉ S) (hw₀L : w₀ v ∈ D.liftedLevel (.inl v))
    (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S)
    [MeasurableSpace (placeCompletion K (.inl v))] [BorelSpace (placeCompletion K (.inl v))]
    (μ : Measure (placeCompletion K (.inl v))) [μ.IsAddHaarMeasure]
    {g : (D.localCocycle (.inl v)).Extension} {s : Fin 2 → (placeCompletion K (.inl v))ˣ}
    (hg : projection (D.localCocycle (.inl v)) g = diagonalMatrixUnits _ s)
    (hcomm : ∀ b : (placeCompletion K (.inl v))ˣ,
      0 < FML.ord (placeCompletion K (.inl v)) ((b : placeCompletion K (.inl v)) - 1) →
      ⁅g, sectionMap (D.localCocycle (.inl v)) (diagonalMatrixUnits _ ![b⁻¹, 1])⁆ = 1)
    (κ : (placeCompletion K (.inl v))ˣ → rootsOfUnity n K)
    (hκ : ∀ b ∈ (kpNumberFieldIntegralRings (K := K) (.inl v)).toSubmonoid.units,
      ⁅g, sectionMap (D.localCocycle (.inl v)) (diagonalMatrixUnits _ ![b⁻¹, 1])⁆ = inl _ (κ b))
    {c X : K} (hc : c ≠ 0) (hX : X ≠ 0) {j l : ℕ} (hj : 1 ≤ j)
    (hcv : v.valuation K c = WithZero.exp (-(j : ℤ)))
    (hXv : v.valuation K X = WithZero.exp (-(l : ℤ)))
    {e : ℕ} (he : 1 ≤ e) (hel : (j : ℤ) - l ≤ e) :
    ∫ x in ordShell ((l : ℤ) - j), localAddChar ψ v (-x) *
        F (.inl v) (g * w₀ v * u v (Multiplicative.ofAdd
          (x * algebraMap K (placeCompletion K (.inl v)) X⁻¹))) ∂μ =
      F (.inl v) (g * (weylWord (D.localCocycle (.inl v)) n
          (-(mapPlaceUnit (.inl v) (Units.mk0 c hc))) * w₀ v)) *
        μ.real (FML.lattice (placeCompletion K (.inl v)) ((l : ℤ) - j + e) : Set _) *
        unitSum S v hv e (fun d => if hd : d = 0 then 0 else
          ((ε (κ (mapPlaceUnit (.inl v) (Units.mk0 d hd))) : ℂˣ) : ℂ) * phase ψ v (X * d / c)) := by
  classical
  have hXord : FML.ord (placeCompletion K (.inl v)) (algebraMap K (placeCompletion K (.inl v)) X) =
      ((l : ℤ) : WithTop ℤ) := by
    rw [ord_algebraMap' v hX, hXv, WithZero.log_exp, neg_neg]
  have hcord : FML.ord (placeCompletion K (.inl v)) (algebraMap K (placeCompletion K (.inl v)) c) =
      ((j : ℤ) : WithTop ℤ) := by
    rw [ord_algebraMap' v hc, hcv, WithZero.log_exp, neg_neg]
  have hr : FML.ord (placeCompletion K (.inl v)) (algebraMap K (placeCompletion K (.inl v)) X⁻¹) =
      ((-(l : ℤ) : ℤ) : WithTop ℤ) := by
    rw [map_inv₀, (FML.ord _).map_inv, hXord]
    rfl
  have ht₀ : FML.ord (placeCompletion K (.inl v))
      (algebraMap K (placeCompletion K (.inl v)) (X / c)) = (((l : ℤ) - j : ℤ) : WithTop ℤ) := by
    rw [map_div₀, div_eq_mul_inv, FML.ord_mul, (FML.ord _).map_inv, hXord, hcord,
      ← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add]
    rfl
  have hf : ∀ x ∈ ordShell ((l : ℤ) - j),
      ∀ w ∈ FML.lattice (placeCompletion K (.inl v)) ((l : ℤ) - j + e),
      localAddChar ψ v (-(x + w)) * F (.inl v) (g * w₀ v * u v (Multiplicative.ofAdd
          ((x + w) * algebraMap K (placeCompletion K (.inl v)) X⁻¹))) =
        localAddChar ψ v (-x) * F (.inl v) (g * w₀ v * u v (Multiplicative.ofAdd
          (x * algebraMap K (placeCompletion K (.inl v)) X⁻¹))) := by
    intro x hx w hw
    have hw' : ((l : ℤ) - j + e : ℤ) ≤ FML.ord (placeCompletion K (.inl v)) w := hw
    have hw0 : -w ∈ FML.lattice (placeCompletion K (.inl v)) 0 := by
      change ((0 : ℤ) : WithTop ℤ) ≤ FML.ord _ (-w)
      rw [FML.ord_neg]
      exact le_trans (WithTop.coe_le_coe.mpr (by omega)) hw'
    have hw1 : w ∈ FML.lattice (placeCompletion K (.inl v)) ((l : ℤ) - j + 1) :=
      le_trans (WithTop.coe_le_coe.mpr (by omega)) hw'
    rw [neg_add, AddChar.map_add_eq_mul, localAddChar_eq_one v ψ hψ hv hw0, mul_one,
      section_shell_invariant D S L hB ωStar ε F hε hFtorus hFright u hu w₀ hw₀ hFunip hL hv hw₀L
        hg hcomm hr (by omega) hx hw1]
  set F₀ := F (.inl v) (g * (weylWord (D.localCocycle (.inl v)) n
    (-(mapPlaceUnit (.inl v) (Units.mk0 c hc))) * w₀ v)) with hF₀
  have key : unitSum S v hv e (fun d => localAddChar ψ v
        (-(algebraMap K (placeCompletion K (.inl v)) (X / c * d))) *
      F (.inl v) (g * w₀ v * u v (Multiplicative.ofAdd
        (algebraMap K (placeCompletion K (.inl v)) (X / c * d) *
          algebraMap K (placeCompletion K (.inl v)) X⁻¹)))) =
      unitSum S v hv e (fun d => F₀ * (if hd : d = 0 then 0 else
        ((ε (κ (mapPlaceUnit (.inl v) (Units.mk0 d hd))) : ℂˣ) : ℂ) *
          phase ψ v (X * d / c))) := by
    refine unitSum_congr he fun d hd => ?_
    have hd0 : d ≠ 0 := by
      rintro rfl
      rw [map_zero] at hd
      exact zero_ne_one hd
    rw [dite_eq_right hd0]
    set cu := mapPlaceUnit (.inl v) (Units.mk0 c hc)
    set du := mapPlaceUnit (.inl v) (Units.mk0 d hd0)
    have hduU : du ∈ (kpNumberFieldIntegralRings (K := K) (.inl v)).toSubmonoid.units :=
      (mem_units_iff_ord' v du).mpr ((valuation_eq_one_iff_ord' v).mp hd)
    have hphase : localAddChar ψ v (-(algebraMap K (placeCompletion K (.inl v)) (X / c * d))) =
        phase ψ v (X * d / c) := by
      rw [localAddChar_neg_algebraMap]
      congr 1
      ring
    have harg : algebraMap K (placeCompletion K (.inl v)) (X / c * d) *
        algebraMap K (placeCompletion K (.inl v)) X⁻¹ =
          (((cu⁻¹ * du : (placeCompletion K (.inl v))ˣ)) : placeCompletion K (.inl v)) := by
      rw [Units.val_mul, Units.val_inv_eq_inv_val]
      change _ = (algebraMap K (placeCompletion K (.inl v)) c)⁻¹ *
        algebraMap K (placeCompletion K (.inl v)) d
      rw [← map_inv₀, ← map_mul, ← map_mul]
      congr 1
      field_simp
    have hinv : ((((cu⁻¹ * du)⁻¹ : (placeCompletion K (.inl v))ˣ)) : placeCompletion K (.inl v)) ∈
        kpNumberFieldIntegralRings (.inl v) := by
      refine (mem_integralRing_iff_ord' v _).mpr ?_
      rw [mul_inv, inv_inv, Units.val_mul]
      rw [FML.ord_mul]
      have hcu : FML.ord (placeCompletion K (.inl v)) ((du⁻¹ : (placeCompletion K (.inl v))ˣ) :
          placeCompletion K (.inl v)) = 0 := by
        rw [Units.val_inv_eq_inv_val, (FML.ord _).map_inv,
          (mem_units_iff_ord' v du).mp hduU, neg_zero]
      rw [hcu, add_zero]
      change 0 ≤ FML.ord _ (algebraMap K (placeCompletion K (.inl v)) c)
      rw [hcord]
      exact WithTop.coe_le_coe.mpr (by omega)
    have hshift := section_weyl_shift D S L hB ωStar ε F hε hFtorus hFright u hu w₀ hw₀ hL hv hw₀L
      (m := g) cu⁻¹ hduU (hκ du hduU)
    rw [inv_inv] at hshift
    rw [hphase, harg, section_weyl_upper_of_nonintegral D S L F hFright u hu w₀ hw₀ hFunip hv hg _
      hinv, hshift]
    ring
  rw [setIntegral_ordShell_eq_unitSum μ hv he ht₀ _ hf, key, unitSum_mul_left]
  ring

include hε hFtorus hFright in
/-- The section at `ζ f(c)⁻¹ W(-c) w₀`, for `f(c) = W(-c) W(1)` the lift of `diag(c, c⁻¹)`. -/
theorem section_diagLift_weyl {v : FinitePlace K} (hv : v ∉ S) (hw₀L : w₀ v ∈ D.liftedLevel (.inl v))
    (hF1 : F (.inl v) 1 = 1) (ζ : rootsOfUnity n K) (cu : (placeCompletion K (.inl v))ˣ) :
    F (.inl v) (inl _ ζ * (diagLift (D.localCocycle (.inl v)) n cu)⁻¹ *
      (weylWord (D.localCocycle (.inl v)) n (-cu) * w₀ v)) = ε ζ := by
  have hn : (n : placeCompletion K (.inl v)) ≠ 0 := degree_ne_zero _
  have hA : ∀ a : rootsOfUnity n K, a ^ n = 1 := coefficient_pow
  have hW : weylWord (D.localCocycle (.inl v)) n (-1) =
      (weylWord (D.localCocycle (.inl v)) n 1)⁻¹ :=
    eq_inv_of_mul_eq_one_right (weylWord_one_mul_neg_one _ n hn hA)
  have heq : inl _ ζ * (diagLift (D.localCocycle (.inl v)) n cu)⁻¹ *
      (weylWord (D.localCocycle (.inl v)) n (-cu) * w₀ v) =
        inl _ ζ * (1 * (weylWord (D.localCocycle (.inl v)) n (-1) * w₀ v)) := by
    rw [hW]
    group
  have hk : weylWord (D.localCocycle (.inl v)) n (-1) * w₀ v ∈ D.liftedLevel (.inl v) :=
    mul_mem (weylWord_mem_liftedLevel D (.inl v) (L.tameAway v hv)
      (units_mem_neg (one_mem_units (.inl v)))) hw₀L
  rw [heq, section_inl_mul D S hB ωStar ε F hε hFtorus v ζ,
    section_mul_liftedLevel D S L F hFright hv 1 hk, hF1, mul_one]

open Classical in
include hε hFtorus hFright hu hw₀ hFunip in
/-- **The local Gauss sum as a shell integral.** At `v ∉ S`, for a modulus `c` of order `j ≥ 1`
and `X` of order `l` at `v`, and `g = ζ f(c)⁻¹`, the integral over the shell of order `l - j` is
`ε(ζ)` times the volume of the lattice of order `l` times the local Gauss sum `gaussLocalK` for
the character `ε⁻¹`. -/
theorem shell_eq_gaussLocalK (hζ : (primitiveRoots n K).Nonempty)
    (hL : IsTrivialOnKPRankTwoWhittakerLevels D L ωStar)
    {v : FinitePlace K} (hv : v ∉ S) (hw₀L : w₀ v ∈ D.liftedLevel (.inl v))
    (hF1 : F (.inl v) 1 = 1) (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S)
    [MeasurableSpace (placeCompletion K (.inl v))] [BorelSpace (placeCompletion K (.inl v))]
    (μ : Measure (placeCompletion K (.inl v))) [μ.IsAddHaarMeasure]
    (ζ : rootsOfUnity n K) {c X : K} (hc : c ≠ 0) (hX : X ≠ 0) {j l : ℕ} (hj : 1 ≤ j)
    (hcv : v.valuation K c = WithZero.exp (-(j : ℤ)))
    (hXv : v.valuation K X = WithZero.exp (-(l : ℤ)))
    {g : (D.localCocycle (.inl v)).Extension}
    (hgdef : g = inl _ ζ *
      (diagLift (D.localCocycle (.inl v)) n (mapPlaceUnit (.inl v) (Units.mk0 c hc)))⁻¹)
    (hcomm : ∀ b : (placeCompletion K (.inl v))ˣ,
      0 < FML.ord (placeCompletion K (.inl v)) ((b : placeCompletion K (.inl v)) - 1) →
      ⁅g, sectionMap (D.localCocycle (.inl v)) (diagonalMatrixUnits _ ![b⁻¹, 1])⁆ = 1)
    (hκ : ∀ b ∈ (kpNumberFieldIntegralRings (K := K) (.inl v)).toSubmonoid.units,
      ⁅g, sectionMap (D.localCocycle (.inl v)) (diagonalMatrixUnits _ ![b⁻¹, 1])⁆ =
        inl _ (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ (.inl v) b
          (mapPlaceUnit (.inl v) (Units.mk0 c hc)))) :
    ∫ x in ordShell ((l : ℤ) - j), localAddChar ψ v (-x) *
        F (.inl v) (g * w₀ v * u v (Multiplicative.ofAdd
          (x * algebraMap K (placeCompletion K (.inl v)) X⁻¹))) ∂μ =
      ((ε ζ : ℂˣ) : ℂ) * μ.real (FML.lattice (placeCompletion K (.inl v)) (l : ℤ) : Set _) *
        gaussLocalK hζ S ε⁻¹ ψ X (Units.mk0 c hc) v := by
  have hn : (n : placeCompletion K (.inl v)) ≠ 0 := degree_ne_zero _
  have hA : ∀ a : rootsOfUnity n K, a ^ n = 1 := coefficient_pow
  set cu := mapPlaceUnit (.inl v) (Units.mk0 c hc) with hcu
  obtain ⟨e, he, hel, hej⟩ : ∃ e : ℕ, 1 ≤ e ∧ (j : ℤ) - l ≤ e ∧ e ≤ j :=
    ⟨max 1 (j - l), le_max_left _ _, by omega, max_le hj (Nat.sub_le _ _)⟩
  have hg : projection (D.localCocycle (.inl v)) g = diagonalMatrixUnits _ ![cu⁻¹, cu] := by
    rw [hgdef, map_mul, map_inv, projection_diagLift _ n hn hA]
    rw [show projection (D.localCocycle (.inl v)) (inl _ ζ) = 1 from rfl, one_mul, ← map_inv]
    congr 1
    funext i
    fin_cases i <;> simp
  rw [shell_eq_unitSum D S L hB ωStar ε F hε hFtorus hFright u hu w₀ hw₀ hFunip ψ hL hv hw₀L hψ μ
    hg hcomm (fun b => WeilHilbertSymbol.kpNumberFieldPlacePairing hζ (.inl v) b cu) hκ hc hX hj
    hcv hXv he hel]
  rw [show F (.inl v) (g * (weylWord (D.localCocycle (.inl v)) n (-cu) * w₀ v)) = ε ζ by
    rw [hgdef]
    exact section_diagLift_weyl D S L hB ωStar ε F hε hFtorus hFright w₀ hv hw₀L hF1 ζ cu]
  have htame := L.tameAway v hv
  have hloc : IsLocallyConstantAt v e (localTermFun hζ ε⁻¹ ψ X (Units.mk0 c hc) v) := by
    refine localTermFun_isLocallyConstantAt hζ ε⁻¹ hψ X (Units.mk0 c hc) hv htame he ?_
    rw [Units.val_mk0, hcv, hXv, ← WithZero.exp_add, WithZero.exp_le_exp]
    omega
  have hsum : unitSum S v hv e (fun d => if hd : d = 0 then 0 else
      ((ε (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ (.inl v)
        (mapPlaceUnit (.inl v) (Units.mk0 d hd)) cu) : ℂˣ) : ℂ) * phase ψ v (X * d / c)) =
      unitSum S v hv e (localTermFun hζ ε⁻¹ ψ X (Units.mk0 c hc) v) := by
    refine unitSum_congr he fun d hd => ?_
    have hd0 : d ≠ 0 := by
      rintro rfl
      rw [map_zero] at hd
      exact zero_ne_one hd
    rw [dite_eq_right hd0, localTermFun_of_ne_zero hζ ε⁻¹ ψ X _ v hd0, Units.val_mk0]
    congr 1
    unfold localPairing
    rw [pairing_swap hζ (.inl v) cu, map_inv, MonoidHom.inv_apply]
  have hgauss : gaussLocalK hζ S ε⁻¹ ψ X (Units.mk0 c hc) v =
      ((Ideal.absNorm v.asIdeal ^ (j - e) : ℕ) : ℂ) *
        unitSum S v hv e (localTermFun hζ ε⁻¹ ψ X (Units.mk0 c hc) v) := by
    rw [gaussLocalK_of_not_mem hζ ε⁻¹ ψ X _ hv,
      toNat_principalDivisor_eq (by rw [Units.val_mk0]; exact hcv)]
    exact unitSum_of_locallyConstant_le he hej hloc
  have hq : LocalField.residueCardinality (placeCompletion K (.inl v)) = Ideal.absNorm v.asIdeal :=
    residueCardinality_eq v
  have hvol : μ.real (FML.lattice (placeCompletion K (.inl v)) ((l : ℤ) - j + e) : Set _) =
      ((Ideal.absNorm v.asIdeal : ℝ) ^ (j - e)) *
        μ.real (FML.lattice (placeCompletion K (.inl v)) (l : ℤ) : Set _) := by
    rw [measureReal_lattice μ _ (l : ℤ), hq]
    congr 1
    rw [show (l : ℤ) - ((l : ℤ) - j + e) = ((j - e : ℕ) : ℤ) by omega, zpow_natCast]
  rw [hsum, hgauss, hvol]
  push_cast
  ring

section Bounds

omit [NumberField K] in
/-- The values of the coefficient character have absolute value one. -/
theorem norm_ε_eq_one (a : rootsOfUnity n K) : ‖((ε a : ℂˣ) : ℂ)‖ = 1 := by
  have h : ((ε a : ℂˣ) : ℂ) ^ n = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, coefficient_pow, map_one, Units.val_one]
  exact Complex.norm_eq_one_of_pow_eq_one h (NeZero.ne n)

include hε hFtorus hFright hu hw₀ in
/-- The unit shift does not change the absolute value of the section. -/
theorem norm_section_weyl_shift (hL : IsTrivialOnKPRankTwoWhittakerLevels D L ωStar)
    {v : FinitePlace K} (hv : v ∉ S) (hw₀L : w₀ v ∈ D.liftedLevel (.inl v))
    {m : (D.localCocycle (.inl v)).Extension} {s : Fin 2 → (placeCompletion K (.inl v))ˣ}
    (hm : projection (D.localCocycle (.inl v)) m = diagonalMatrixUnits _ s)
    (z : (placeCompletion K (.inl v))ˣ) {b : (placeCompletion K (.inl v))ˣ}
    (hb : b ∈ (kpNumberFieldIntegralRings (K := K) (.inl v)).toSubmonoid.units) :
    ‖F (.inl v) (m * (weylWord (D.localCocycle (.inl v)) n (-(z * b)⁻¹) * w₀ v))‖ =
      ‖F (.inl v) (m * (weylWord (D.localCocycle (.inl v)) n (-z⁻¹) * w₀ v))‖ := by
  set k := sectionMap (D.localCocycle (.inl v)) (diagonalMatrixUnits _ ![b⁻¹, 1])
  have hproj : projection (D.localCocycle (.inl v)) ⁅m, k⁆ = 1 := by
    rw [map_commutatorElement, hm, show projection (D.localCocycle (.inl v)) k =
      diagonalMatrixUnits _ ![b⁻¹, 1] from rfl, commutatorElement_eq_one_iff_commute]
    exact (Commute.all s ![b⁻¹, 1]).map _
  have hζ := eq_inl_left_of_projection _ hproj
  rw [section_weyl_shift D S L hB ωStar ε F hε hFtorus hFright u hu w₀ hw₀ hL hv hw₀L z hb hζ,
    norm_mul, norm_ε_eq_one, one_mul]

include hε hFtorus hFright in
/-- At `ζ f(c)⁻¹ W(-c β) w₀` the section has the absolute value of the section at the coroot
word of `β`. -/
theorem norm_section_diagLift_weyl {v : FinitePlace K} (hv : v ∉ S)
    (hw₀L : w₀ v ∈ D.liftedLevel (.inl v)) (ζ : rootsOfUnity n K)
    (c β : (placeCompletion K (.inl v))ˣ) :
    ‖F (.inl v) (inl _ ζ * (diagLift (D.localCocycle (.inl v)) n c)⁻¹ *
      (weylWord (D.localCocycle (.inl v)) n (-(c * β)) * w₀ v))‖ =
      ‖F (.inl v) (kpLocalCorootLift (D.localCocycle (.inl v)) n fin2_zero_ne_one β)‖ := by
  have hn : (n : placeCompletion K (.inl v)) ≠ 0 := degree_ne_zero _
  have hA : ∀ a : rootsOfUnity n K, a ^ n = 1 := coefficient_pow
  set τ := D.localCocycle (.inl v)
  set h := kpLocalCorootLift τ n fin2_zero_ne_one β
  have hW : weylWord τ n (-1) = (weylWord τ n 1)⁻¹ :=
    eq_inv_of_mul_eq_one_right (weylWord_one_mul_neg_one _ n hn hA)
  have hWc : weylWord τ n (-(c * β)) = diagLift τ n (c * β) * weylWord τ n (-1) := by
    rw [hW]
    change _ = weylWord τ n (-(c * β)) * weylWord τ n 1 * (weylWord τ n 1)⁻¹
    group
  have hproj : projection τ ((diagLift τ n c)⁻¹ * diagLift τ n (c * β) * h⁻¹) = 1 := by
    rw [map_mul, map_mul, map_inv, map_inv, projection_diagLift _ n hn hA,
      projection_diagLift _ n hn hA, projection_coroot _ n hn hA, ← map_inv, ← map_inv,
      ← map_mul, ← map_mul]
    rw [show (![c, c⁻¹])⁻¹ * ![c * β, (c * β)⁻¹] * (![β, β⁻¹])⁻¹ = 1 by
      funext i
      fin_cases i <;> simp [mul_comm]]
    exact map_one _
  have hx := eq_inl_left_of_projection _ hproj
  set a := ((diagLift τ n c)⁻¹ * diagLift τ n (c * β) * h⁻¹).left
  have hfac : (diagLift τ n c)⁻¹ * diagLift τ n (c * β) = inl τ a * h := by
    rw [← hx]
    group
  have hk : weylWord τ n (-1) * w₀ v ∈ D.liftedLevel (.inl v) :=
    mul_mem (weylWord_mem_liftedLevel D (.inl v) (L.tameAway v hv)
      (units_mem_neg (one_mem_units (.inl v)))) hw₀L
  have heq : inl τ ζ * (diagLift τ n c)⁻¹ * (weylWord τ n (-(c * β)) * w₀ v) =
      inl τ (ζ * a) * (h * (weylWord τ n (-1) * w₀ v)) := by
    rw [hWc, map_mul, mul_assoc (inl τ ζ), ← mul_assoc ((diagLift τ n c)⁻¹),
      ← mul_assoc ((diagLift τ n c)⁻¹), hfac]
    group
  rw [heq, section_inl_mul D S hB ωStar ε F hε hFtorus v (ζ * a),
    section_mul_liftedLevel D S L F hFright hv h hk, norm_mul, norm_ε_eq_one, one_mul]

end Bounds

end Langlands.KazhdanPatterson.KPRankTwoGaussExpansion
