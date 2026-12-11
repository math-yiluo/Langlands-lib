import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussExpansionFibre

/-! # The character of the Gauss sum series as a product of local weights -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPRankTwoGaussExpansion

open Function
open Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GaloisCohomology (unitsPow mem_unitsPow)
open KTheory (NumberFieldPlace placeCompletion)
open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open GroupScheme.GeneralLinear (diagonalMatrixUnits)
open KPRankTwoGaussFactor (mapPlaceUnit)
open GlobalClassFieldTheory.Reciprocity
open scoped NNReal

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

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs

variable {S : Finset (FinitePlace K)} (P : SectionData (D₀) S) (A : ArithData (D₀) P)

local notation "ν" => kpRankTwoWhittakerLocalWeight (D₀) S P.hB P.ωStar

include hcoeff in
/-- The local weight of `f_v(bⁿ)`. -/
theorem weight_diagLift_npow (v : NumberFieldPlace K) (b : (placeCompletion K v)ˣ) :
    ν v (diagLift ((D₀).localCocycle v) n (b ^ n)) =
      (A.χ.onIdeles (kpPlaceIdeleInclusion v b) : ℂ) *
        ((((IdeleAbsoluteValue.full K (kpPlaceIdeleInclusion v b) : ℝ≥0) : ℝ) : ℂ)) ^ n := by
  rw [diagLift_eq hζ hc ρ hJ s hs hcoeff v, map_pow, coefficient_pow, map_one, one_mul]
  exact weight_coroot_pow hζ hc ρ hJ s hs hcoeff S P.hB P.ωStar A.hle A.hext A.hχ v b

include hcoeff in
/-- The local weight of `f_v(bⁿ)` at a finite place. -/
theorem weight_diagLift_npow_inl (v : FinitePlace K) (b : (placeCompletion K (.inl v))ˣ) :
    ν (.inl v) (diagLift ((D₀).localCocycle (.inl v)) n (b ^ n)) =
      (A.χ.finiteComponent v (Units.map (finitePlaceCompletionRingEquiv v).toMonoidHom b) : ℂ) *
        ((‖finitePlaceCompletionRingEquiv v (b : placeCompletion K (.inl v))‖ : ℝ) : ℂ) ^ n := by
  refine (weight_diagLift_npow hζ hc ρ hJ s hs hcoeff P A (.inl v) b).trans ?_
  rw [kpPlaceIdeleInclusion_inl, IdeleAbsoluteValue.coe_full_finiteIdeleInclusion]
  rfl

include hcoeff in
/-- The local weight of `f_w(bⁿ)` at an infinite place. -/
theorem weight_diagLift_npow_inr (w : InfinitePlace K) (b : (placeCompletion K (.inr w))ˣ) :
    ν (.inr w) (diagLift ((D₀).localCocycle (.inr w)) n (b ^ n)) =
      (A.χ.infiniteComponent w b : ℂ) *
        ((‖(id b.val : InfiniteCompletion K w)‖ ^ w.mult : ℝ) : ℂ) ^ n := by
  have h1 : kpPlaceIdeleInclusion (.inr w) b = infiniteIdeleInclusion K w b :=
    kpPlaceIdeleInclusion_inr w b
  have h2 := IdeleAbsoluteValue.coe_full_infiniteIdeleInclusion (F := K) w b
  refine (weight_diagLift_npow hζ hc ρ hJ s hs hcoeff P A (.inr w) b).trans ?_
  rw [h1, h2]
  rfl

/-- The image of a field element in the completion at a finite place, in the two models. -/
theorem completionRingEquiv_algebraMap (v : FinitePlace K) (x : K) :
    finitePlaceCompletionRingEquiv v (algebraMap K (placeCompletion K (.inl v)) x) =
      algebraMap K (FiniteCompletion K v) x :=
  congrArg (fun a : Adeles K => a.2 v) (kpNumberFieldAdeleEquiv_diagonal x)

include hcoeff in
/-- The local weight of `f_v(c)` at a place of `S`, for `c` an `n`-th power there. -/
theorem weight_diagLift_of_pow_inl (v : FinitePlace K) (c : Kˣ) (b : (FiniteCompletion K v)ˣ)
    (hb : b ^ n = Units.map (algebraMap K (FiniteCompletion K v)).toMonoidHom c) :
    ν (.inl v) (diagLift ((D₀).localCocycle (.inl v)) n (mapPlaceUnit (.inl v) c)) =
      (A.χ.finiteComponent v b : ℂ) * ((‖(b : FiniteCompletion K v)‖ : ℝ) : ℂ) ^ n := by
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : (placeCompletion K (.inl v))ˣ,
      Units.map (finitePlaceCompletionRingEquiv v).toMonoidHom b₀ = b :=
    ⟨Units.map (finitePlaceCompletionRingEquiv v).symm.toMonoidHom b,
      Units.ext ((finitePlaceCompletionRingEquiv v).apply_symm_apply _)⟩
  have hb₂ : finitePlaceCompletionRingEquiv v (b₀ : placeCompletion K (.inl v)) =
      (b : FiniteCompletion K v) := congrArg Units.val hb₀
  have hc0 : mapPlaceUnit (.inl v) c = b₀ ^ n := by
    apply Units.ext
    apply (finitePlaceCompletionRingEquiv v).injective
    have h1 : finitePlaceCompletionRingEquiv v
        ((b₀ ^ n : (placeCompletion K (.inl v))ˣ) : placeCompletion K (.inl v)) =
        ((b ^ n : (FiniteCompletion K v)ˣ) : FiniteCompletion K v) := by
      rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, ← hb₂]
      exact map_pow (finitePlaceCompletionRingEquiv v) _ n
    rw [h1, hb]
    exact completionRingEquiv_algebraMap v (c : K)
  refine (congrArg (fun x => ν (.inl v) (diagLift ((D₀).localCocycle (.inl v)) n x)) hc0).trans
    ((weight_diagLift_npow_inl hζ hc ρ hJ s hs hcoeff P A v b₀).trans ?_)
  rw [hb₀, hb₂]

include hcoeff in
/-- The local weight of `f_w(c)` at an infinite place. -/
theorem weight_diagLift_of_pow_inr (w : InfinitePlace K) (c : Kˣ) (b : (InfiniteCompletion K w)ˣ)
    (hb : b ^ n = Units.map (algebraMap K (InfiniteCompletion K w)).toMonoidHom c) :
    ν (.inr w) (diagLift ((D₀).localCocycle (.inr w)) n (mapPlaceUnit (.inr w) c)) =
      (A.χ.infiniteComponent w b : ℂ) *
        ((‖(b : InfiniteCompletion K w)‖ ^ w.mult : ℝ) : ℂ) ^ n := by
  have hc0 : mapPlaceUnit (.inr w) c = b ^ n := hb.symm
  exact (congrArg (fun x => ν (.inr w) (diagLift ((D₀).localCocycle (.inr w)) n x)) hc0).trans
    (weight_diagLift_npow_inr hζ hc ρ hJ s hs hcoeff P A w b)

private theorem inv_mul_zpow_eq (u : ℂˣ) (r : ℝ) (m : ℕ) :
    ((u⁻¹ : ℂˣ) : ℂ) * ((r ^ (-(m : ℤ)) : ℝ) : ℂ) = ((u : ℂ) * ((r : ℝ) : ℂ) ^ m)⁻¹ := by
  rw [mul_inv, Units.val_inv_eq_inv_val, zpow_neg, zpow_natCast]
  push_cast
  rfl

private theorem inv_mul_zpow_eq' (u : ℂˣ) (r : ℝ) (m k : ℕ) :
    ((u⁻¹ : ℂˣ) : ℂ) * ((r ^ (-((m * k : ℕ) : ℤ)) : ℝ) : ℂ) =
      ((u : ℂ) * ((r ^ k : ℝ) : ℂ) ^ m)⁻¹ := by
  rw [mul_inv, Units.val_inv_eq_inv_val, zpow_neg, zpow_natCast]
  push_cast
  rw [← pow_mul, mul_comm k m]

include hcoeff in
/-- **The character `φ` through the local weights.** At an element `c` that is an `n`-th power at
the places of `S` and at infinity, `φ(c)` is the product of the inverse local weights of the lifts
`f_v(c)` of `diag(c, c⁻¹)` over the places of `S` and the infinite places. -/
theorem onDiagonal_eq_prod_weight (c : kpGaussLocallyNthPowers S n) :
    (A.φ.onDiagonal c : ℂ) =
      (∏ v : ↥S, (ν (.inl v.val) (diagLift ((D₀).localCocycle (.inl v.val)) n
          (mapPlaceUnit (.inl v.val) c.val)))⁻¹) *
        ∏ w : InfinitePlace K, (ν (.inr w) (diagLift ((D₀).localCocycle (.inr w)) n
          (mapPlaceUnit (.inr w) c.val)))⁻¹ := by
  classical
  obtain ⟨hf, hi⟩ := Subgroup.mem_inf.mp c.property
  have hpf : ∀ v : ↥S, Units.map (algebraMap K (FiniteCompletion K v.val)).toMonoidHom c.val ∈
      unitsPow (FiniteCompletion K v.val) n := fun v => Subgroup.mem_iInf.mp hf v
  have hpi : ∀ w : InfinitePlace K,
      Units.map (algebraMap K (InfiniteCompletion K w)).toMonoidHom c.val ∈
        unitsPow (InfiniteCompletion K w) n := fun w => Subgroup.mem_iInf.mp hi w
  choose b hb using fun v : ↥S => mem_unitsPow.mp (hpf v)
  choose b' hb' using fun w : InfinitePlace K => mem_unitsPow.mp (hpi w)
  have hdiag : kpGaussLocalPowerDiagonal c =
      ((fun v => ⟨b v ^ n, mem_unitsPow.mpr ⟨b v, rfl⟩⟩,
        fun w => ⟨b' w ^ n, mem_unitsPow.mpr ⟨b' w, rfl⟩⟩) : KPGaussLocalPowerGroup K S n) :=
    Prod.ext (funext fun v => Subtype.ext (hb v).symm) (funext fun w => Subtype.ext (hb' w).symm)
  rw [KPGaussSeriesCharacter.onDiagonal, hdiag, A.hφ b b']
  congr 1
  · refine Finset.prod_congr rfl fun v _ => ?_
    rw [weight_diagLift_of_pow_inl hζ hc ρ hJ s hs hcoeff P A v.val c.val (b v) (hb v)]
    exact inv_mul_zpow_eq _ _ n
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [weight_diagLift_of_pow_inr hζ hc ρ hJ s hs hcoeff P A w c.val (b' w) (hb' w)]
    exact inv_mul_zpow_eq' _ _ n w.mult

end Langlands.KazhdanPatterson.KPRankTwoGaussExpansion
