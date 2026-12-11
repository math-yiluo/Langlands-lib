import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussExpansionPieces
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussExpansionGlobalDiag
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussExpansionWeilBound
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussExpansionPlaceS

/-! # The local pieces of the rank-two Whittaker terms at the translates of a modulus -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPRankTwoGaussExpansion

open Function MeasureTheory
open Langlands.Global Langlands.Covering.GenuineAutomorphic
open KTheory (NumberFieldPlace placeCompletion)
open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open GroupScheme.GeneralLinear (diagonalMatrixUnits)
open KPRankTwoGaussFactor (mapPlaceUnit)
open KPRankTwoGaussPrime (gaussLocalK)
open scoped commutatorElement

attribute [local instance] trivialCoefficientAction placeValuativeRel
  placeIsNonarchimedeanLocalField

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
  (hTor : Function.Injective (typeATorusQuotientProjection 2 K))


/-- The arithmetic data of §II.3: the quasicharacter `ω` extended by `ω_*`, the root-power Hecke
character `χ`, and the character `φ` of the Gauss sum series with its absolute exponent. -/
structure ArithData {S : Finset (FinitePlace K)}
    (D : RestrictedProductCocycleData (adelicTameLinearLevel
      (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2)
      (rootsOfUnity n K)) (P : SectionData D S) where
  ω : kpPowerCenterPreimage D 0 →* ℂˣ
  hle : kpPowerCenterPreimage D 0 ≤ kpRankTwoWhittakerAdelicTorus D S
  hext : ∀ m : kpPowerCenterPreimage D 0, P.ωStar ⟨m, hle m.2⟩ = ω m
  χ : HeckeCharacter K
  hχ : IsKPRootPowerHeckeCharacter D 0 ω 0 1 χ
  φ : KPGaussSeriesCharacter K S n
  hφ : IsRootPowerRelation φ χ
  σφ : ℝ
  hσ : φ.HasAbsoluteExponent σφ
  hσ1 : 1 < σφ

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs
set_option hygiene false in
local notation "σ₀" => WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ 0 hc ρ hJ s hs hcoeff hTor

/-- The translate `γ_c = (c⁻¹ t₁⁻¹, c t₀⁻¹)` attached to a modulus `c`. -/
def translate (t : Fin 2 → Kˣ) (c : Kˣ) : Fin 2 → Kˣ := ![c⁻¹ * (t 1)⁻¹, c * (t 0)⁻¹]

include hcoeff hTor in
/-- **The conjugated translate at a modulus.** The local elements `g_v` of the translate `γ_c`
are, up to a central family of total coefficient one, the inverses of the local lifts `f_v(c)`
of `diag(c, c⁻¹)`. -/
theorem gElt_translate {S : Finset (FinitePlace K)} (P : SectionData (D₀) S)
    (y : (Fin 2 → Kˣ) → (D₀).RestrictedLocalCovers)
    (hy : ∀ γ, (D₀).coverMap (y γ) = σ₀ (diagonalMatrixUnits K γ))
    {s' : (D₀).RestrictedLocalCovers}
    (hs' : (D₀).coverMap s' = σ₀ (GeneralLinear.permutation 2 K Fin.revPerm))
    (t : Fin 2 → Kˣ) (c : Kˣ) :
    ∃ a : (D₀).RestrictedLocalCovers, a ∈ (D₀).coverMap.ker ∧
      (∀ v : FinitePlace K, gElt (D₀) P y t (translate t c) v =
        inl _ (a (.inl v)).left * (diagLift ((D₀).localCocycle (.inl v)) n
          (mapPlaceUnit (.inl v) c))⁻¹) ∧
      ∀ w : InfinitePlace K, y (translate t c) (.inr w) *
          (s' (.inr w) * y t (.inr w) * (s' (.inr w))⁻¹) =
        inl _ (a (.inr w)).left * (diagLift ((D₀).localCocycle (.inr w)) n
          (mapPlaceUnit (.inr w) c))⁻¹ := by
  obtain ⟨a, ha, heq⟩ := exists_ker_diag hζ hc ρ hJ s hs hcoeff hTor y hy hs' t c
  have hloc : ∀ v : NumberFieldPlace K, y (translate t c) v * (s' v * y t v * (s' v)⁻¹) =
      inl _ (a v).left * (diagLift ((D₀).localCocycle v) n (mapPlaceUnit v c))⁻¹ := by
    intro v
    have h := congrArg (fun x : (D₀).RestrictedLocalCovers => x v) heq
    simp only at h
    rw [← diagFamily_apply, ← eq_inl_of_mem_ker (D₀) ha v]
    change y (translate t c) v * (s' v * y t v * (s' v)⁻¹) = a v * (diagFamily (D₀) c v)⁻¹
    rw [← mul_assoc, ← mul_assoc]
    exact h
  refine ⟨a, ha, fun v => ?_, fun w => hloc (.inr w)⟩
  rw [gElt, conj_eq_of_projection_eq _ ((P.hw₀ v).trans
    (right_of_coverMap_weyl hζ hc ρ hJ s hs hcoeff hTor hs' (.inl v)).symm)]
  exact hloc (.inl v)

include hcoeff hTor in
/-- The rational lifts of diagonal matrices lie over the local images at every place. -/
theorem projection_y (y : (Fin 2 → Kˣ) → (D₀).RestrictedLocalCovers)
    (hy : ∀ γ, (D₀).coverMap (y γ) = σ₀ (diagonalMatrixUnits K γ)) (γ : Fin 2 → Kˣ)
    (v : NumberFieldPlace K) :
    projection ((D₀).localCocycle v) (y γ v) =
      diagonalMatrixUnits (placeCompletion K v) (fun i => mapPlaceUnit v (γ i)) := by
  change (y γ v).right = _
  rw [← (D₀).coverMap_right_apply, hy, rationalLift_right_apply hζ hc ρ hJ s hs hcoeff hTor]
  apply Units.ext
  ext i j
  simp only [Matrix.GeneralLinearGroup.map, coe_diag]
  fin_cases i <;> fin_cases j <;> simp [mapPlaceUnit]

omit [NumberField K] [NeZero n] in
theorem projection_inl_mul_diagLift_inv {F A : Type u} [Field F] [CommGroup A]
    (τ : CentralTwoCocycle (GeneralLinear 2 F) A) (hn : (n : F) ≠ 0) (hA : ∀ a : A, a ^ n = 1)
    (ζ : A) (c : Fˣ) :
    projection τ (inl τ ζ * (diagLift τ n c)⁻¹) = diagonalMatrixUnits F ![c⁻¹, c] := by
  rw [map_mul, map_inv, projection_diagLift τ n hn hA]
  rw [show projection τ (inl τ ζ) = 1 from rfl, one_mul, ← map_inv]
  congr 1
  funext i
  fin_cases i <;> simp

include hcoeff hTor in
/-- **The Jacquet factor of a translate outside `S` as the sum of its pieces.** -/
theorem jacquetFactor_translate_eq_tsum {S : Finset (FinitePlace K)} (P : SectionData (D₀) S)
    (A : ArithData (D₀) P) (ψ : AddChar (Adeles K) Circle)
    (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S)
    (μ : ∀ v : FinitePlace K, @Measure (placeCompletion K (.inl v)) (borel _))
    (hHaar : ∀ v : FinitePlace K,
      letI : MeasurableSpace (KTheory.placeCompletion K (.inl v)) := borel _;
      (μ v).IsAddHaarMeasure)
    (y : (Fin 2 → Kˣ) → (D₀).RestrictedLocalCovers)
    (hy : ∀ γ, (D₀).coverMap (y γ) = σ₀ (diagonalMatrixUnits K γ))
    {s' : (D₀).RestrictedLocalCovers}
    (hs' : (D₀).coverMap s' = σ₀ (GeneralLinear.permutation 2 K Fin.revPerm))
    (t : Fin 2 → Kˣ) (c : Kˣ) {v : FinitePlace K} (hv : v ∉ S) :
    jacquetFactor (D₀) P ψ μ y t (translate t c) v =
      ∑' k, localPiece (D₀) P ψ μ y t (translate t c) v k := by
  obtain ⟨a, -, hfin, -⟩ := gElt_translate hζ hc ρ hJ s hs hcoeff hTor P y hy hs' t c
  have hn : (n : placeCompletion K (.inl v)) ≠ 0 := degree_ne_zero _
  have hA : ∀ a : rootsOfUnity n K, a ^ n = 1 := coefficient_pow
  set cu := mapPlaceUnit (.inl v) c with hcu
  have hg : projection _ (gElt (D₀) P y t (translate t c) v) =
      diagonalMatrixUnits _ ![cu⁻¹, cu] := by
    rw [hfin v]
    exact projection_inl_mul_diagLift_inv _ hn hA _ cu
  have hcord : FML.ord (placeCompletion K (.inl v)) (cu : placeCompletion K (.inl v)) =
      ((-WithZero.log (v.valuation K (c : K)) : ℤ) : WithTop ℤ) :=
    ord_algebraMap' v c.ne_zero
  let _ : MeasurableSpace (placeCompletion K (.inl v)) := borel _
  have _ : BorelSpace (placeCompletion K (.inl v)) := ⟨rfl⟩
  have _ := hHaar v
  refine jacquetFactor_eq_tsum_localPiece (D₀) P ψ μ y t hv hψ (hHaar v)
    (projection_y hζ hc ρ hJ s hs hcoeff hTor y hy t (.inl v)) (translate t c) hg
    (fun b hb => commutator_principalUnit hζ hc ρ hJ s hs hcoeff (P.L.tameAway v hv) hg b hb) ?_
  rw [hfin v]
  exact summable_shell_norm_diagLift hζ hc ρ hJ s hs hcoeff S P.L P.hB P.ωStar P.ε P.F P.hε
    P.hFtorus P.hFright P.u P.hu P.w₀ P.hw₀ P.hL P.hεinj P.hF1 A.hle A.hext A.hχ A.φ A.hφ A.hσ hv
    (P.hw₀L v hv) (a (.inl v)).left cu hcord A.hσ1 P.hFunip (μ v) (ord_rElt t v)

section Diagonal

variable {S : Finset (FinitePlace K)} (P : SectionData (D₀) S)
  (ψ : AddChar (Adeles K) Circle)
  (μ : ∀ v : FinitePlace K, @Measure (placeCompletion K (.inl v)) (borel _))
  (y : (Fin 2 → Kˣ) → (D₀).RestrictedLocalCovers) (t : Fin 2 → Kˣ)

omit [NeZero n] in
theorem rElt_eq_inv (v : FinitePlace K) :
    rElt t v = algebraMap K (placeCompletion K (.inl v)) (((t 0 : K) / (t 1 : K))⁻¹) := by
  rw [rElt]
  congr 1
  rw [Units.val_inv_eq_inv_val, inv_div, div_eq_mul_inv]

omit [NeZero n] in
theorem lElt_eq {v : FinitePlace K} {l : ℤ}
    (hXv : v.valuation K ((t 0 : K) / (t 1 : K)) = WithZero.exp (-l)) : lElt t v = l := by
  rw [lElt, show (t 1 : K) * ((t 0)⁻¹ : Kˣ) = ((t 0 : K) / (t 1 : K))⁻¹ by
    rw [Units.val_inv_eq_inv_val, inv_div, div_eq_mul_inv], map_inv₀, hXv, ← WithZero.exp_neg,
    neg_neg, WithZero.log_exp]

include hcoeff in
/-- **The piece of the Gauss sum.** At `v ∉ S`, if `g_v = ζ f_v(c)⁻¹` with `c` of order `j ≥ 1`
and `X = t₀ / t₁` of order `l ≥ 0`, the piece in degree `j` is `ε(ζ) vol(𝔭^l)` times the local
Gauss sum of `c` for `ε⁻¹`. -/
theorem localPiece_eq_gaussLocalK (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S)
    (hHaar : ∀ v : FinitePlace K,
      letI : MeasurableSpace (KTheory.placeCompletion K (.inl v)) := borel _;
      (μ v).IsAddHaarMeasure)
    (γ : Fin 2 → Kˣ) {v : FinitePlace K} (hv : v ∉ S) (ζ : rootsOfUnity n K) (c : Kˣ)
    (hgE : gElt (D₀) P y t γ v =
      inl _ ζ * (diagLift ((D₀).localCocycle (.inl v)) n (mapPlaceUnit (.inl v) c))⁻¹)
    {j l : ℕ} (hj : 1 ≤ j) (hcv : v.valuation K (c : K) = WithZero.exp (-(j : ℤ)))
    (hXv : v.valuation K ((t 0 : K) / (t 1 : K)) = WithZero.exp (-(l : ℤ))) :
    localPiece (D₀) P ψ μ y t γ v j =
      ((P.ε ζ : ℂˣ) : ℂ) *
        (letI : MeasurableSpace (placeCompletion K (.inl v)) := borel _;
          (μ v).real (FML.lattice (placeCompletion K (.inl v)) (l : ℤ) : Set _)) *
        gaussLocalK hζ S P.ε⁻¹ ψ ((t 0 : K) / (t 1 : K)) c v := by
  classical
  let _ : MeasurableSpace (placeCompletion K (.inl v)) := borel _
  have _ : BorelSpace (placeCompletion K (.inl v)) := ⟨rfl⟩
  have _ := hHaar v
  have hn : (n : placeCompletion K (.inl v)) ≠ 0 := degree_ne_zero _
  have hA : ∀ a : rootsOfUnity n K, a ^ n = 1 := coefficient_pow
  have hX0 : (t 0 : K) / (t 1 : K) ≠ 0 := div_ne_zero (t 0).ne_zero (t 1).ne_zero
  have hc' : Units.mk0 (c : K) c.ne_zero = c := Units.mk0_val c c.ne_zero
  have hg : projection _ (gElt (D₀) P y t γ v) =
      diagonalMatrixUnits _ ![(mapPlaceUnit (.inl v) c)⁻¹, mapPlaceUnit (.inl v) c] := by
    rw [hgE]
    exact projection_inl_mul_diagLift_inv _ hn hA _ _
  unfold localPiece
  simp only [hv, ite_false]
  unfold shellPiece
  rw [ite_eq_right (by omega), ite_eq_left (by omega), lElt_eq t hXv, rElt_eq_inv]
  have h := shell_eq_gaussLocalK (D₀) S P.L P.hB P.ωStar P.ε P.F P.hε P.hFtorus P.hFright P.u
    P.hu P.w₀ P.hw₀ P.hFunip ψ hζ P.hL hv (P.hw₀L v hv) (P.hF1 v hv) hψ (μ v) ζ c.ne_zero hX0 hj
    hcv hXv (g := gElt (D₀) P y t γ v) (by rw [hgE, hc'])
    (fun b hb => commutator_principalUnit hζ hc ρ hJ s hs hcoeff (P.L.tameAway v hv) hg b hb)
    (fun b _ => by
      rw [commutator_diag_unit hζ hc ρ hJ s hs hcoeff (.inl v) hg b, hc']
      rfl)
  rw [hc'] at h
  exact h

/-- At `v ∉ S`, if `g_v = ζ f_v(c)⁻¹` with `c` a unit at `v` and `X = t₀ / t₁` integral at `v`,
the piece in degree zero is `ε(ζ) vol(𝔭^l)`. -/
theorem localPiece_zero_of_unit (γ : Fin 2 → Kˣ) {v : FinitePlace K} (hv : v ∉ S)
    (ζ : rootsOfUnity n K) (c : Kˣ)
    (hgE : gElt (D₀) P y t γ v =
      inl _ ζ * (diagLift ((D₀).localCocycle (.inl v)) n (mapPlaceUnit (.inl v) c))⁻¹)
    (hcv : v.valuation K (c : K) = 1) {l : ℕ}
    (hXv : v.valuation K ((t 0 : K) / (t 1 : K)) = WithZero.exp (-(l : ℤ))) :
    localPiece (D₀) P ψ μ y t γ v 0 =
      ((P.ε ζ : ℂˣ) : ℂ) *
        (letI : MeasurableSpace (placeCompletion K (.inl v)) := borel _;
          (μ v).real (FML.lattice (placeCompletion K (.inl v)) (l : ℤ) : Set _)) := by
  classical
  let _ : MeasurableSpace (placeCompletion K (.inl v)) := borel _
  have hcU : mapPlaceUnit (.inl v) c ∈
      (kpNumberFieldIntegralRings (K := K) (.inl v)).toSubmonoid.units :=
    (mem_units_iff_ord' v _).mpr ((valuation_eq_one_iff_ord' v).mp hcv)
  have hk : (diagLift ((D₀).localCocycle (.inl v)) n (mapPlaceUnit (.inl v) c))⁻¹ ∈
      (D₀).liftedLevel (.inl v) :=
    inv_mem (diagLift_mem_liftedLevel (D₀) (.inl v) (P.L.tameAway v hv) hcU)
  have hF : P.F (.inl v) (gElt (D₀) P y t γ v) = P.ε ζ := by
    rw [hgE, section_inl_mul (D₀) S P.hB P.ωStar P.ε P.F P.hε P.hFtorus v,
      show (diagLift ((D₀).localCocycle (.inl v)) n (mapPlaceUnit (.inl v) c))⁻¹ =
        1 * (diagLift ((D₀).localCocycle (.inl v)) n (mapPlaceUnit (.inl v) c))⁻¹ by rw [one_mul],
      section_mul_liftedLevel (D₀) S P.L P.F P.hFright hv 1 hk, P.hF1 v hv, mul_one]
  unfold localPiece
  simp only [hv, ite_false]
  unfold shellPiece
  rw [ite_eq_left rfl, lElt_eq t hXv, ite_eq_left (by positivity), hF]

end Diagonal

end Langlands.KazhdanPatterson.KPRankTwoGaussExpansion
