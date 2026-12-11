import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussExpansionLocalSections

/-! # The rational lift on unipotent and diagonal matrices in the rank-two Weil cover -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPRankTwoGaussExpansion

open Filter
open Langlands.Global Langlands.Covering.GenuineAutomorphic
open KTheory (NumberFieldPlace placeCompletion)
open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open GroupScheme.GeneralLinear (diagonalMatrixUnits)
open Langlands.Geometry.Building.GeneralLinearParahoric (transvectionUnit)

attribute [local instance] trivialCoefficientAction

universe u

section HomExt

variable {G A : Type*} [Group G] [CommGroup A] (τ : CentralTwoCocycle G A)

/-- Two homomorphisms from a uniquely divisible group into a central extension with the same
projections coincide when the coefficients are killed by `n` and the group is `n`-divisible. -/
theorem hom_ext_of_right {M : Type*} [AddCommGroup M] (n : ℕ) (hA : ∀ a : A, a ^ n = 1)
    (hdiv : ∀ x : M, ∃ y : M, n • y = x) {f g : Multiplicative M →* τ.Extension}
    (h : ∀ x, (f x).right = (g x).right) : f = g := by
  refine MonoidHom.ext fun x => ?_
  obtain ⟨y, hy⟩ := hdiv (Multiplicative.toAdd x)
  have hx : x = Multiplicative.ofAdd y ^ n := by
    rw [← ofAdd_nsmul, hy, ofAdd_toAdd]
  set a := f (Multiplicative.ofAdd y) * (g (Multiplicative.ofAdd y))⁻¹
  have hq : a.right = 1 := by
    change projection τ a = 1
    simp only [a, map_mul, map_inv]
    change (f (Multiplicative.ofAdd y)).right * ((g (Multiplicative.ofAdd y)).right)⁻¹ = 1
    rw [h, mul_inv_cancel]
  have ha : a = inl τ a.left := NormalizedTwoCocycle.Extension.ext rfl hq
  have hf : f (Multiplicative.ofAdd y) = inl τ a.left * g (Multiplicative.ofAdd y) := by
    rw [← ha, inv_mul_cancel_right]
  have hcomm : Commute (inl τ a.left) (g (Multiplicative.ofAdd y)) :=
    (Subgroup.mem_center_iff.mp (CentralTwoCocycle.inl_mem_center τ a.left) _).symm
  rw [hx, map_pow, map_pow, hf, hcomm.mul_pow, ← map_pow, hA, map_one, one_mul]

end HomExt

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel
    (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2)
    (rootsOfUnity n K))

/-- The field is `n`-divisible. -/
theorem field_nsmul_surjective' (x : K) : ∃ y : K, n • y = x :=
  ⟨x / n, by rw [nsmul_eq_mul]; field_simp [Nat.cast_ne_zero.mpr (NeZero.ne n)]⟩

/-- The family of local lifts of a rational parameter along local homomorphisms that map the
integers into the lifted levels at the tame places. -/
def localFamily (P : ∀ v : NumberFieldPlace K,
      Multiplicative (placeCompletion K v) →* (D.localCocycle v).Extension)
    (hP : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n, ∀ t ∈ kpNumberFieldIntegralRings v,
      P v (Multiplicative.ofAdd t) ∈ D.liftedLevel v) :
    Multiplicative K →* D.RestrictedLocalCovers where
  toFun t := ⟨fun v => P v (Multiplicative.ofAdd (algebraMap K (placeCompletion K v)
      (Multiplicative.toAdd t))), by
    filter_upwards [eventually_kpNumberFieldTamePlaces (K := K) n,
      (kpNumberFieldAdeleDiagonal (K := K) (Multiplicative.toAdd t)).2] with v hv ht
    exact hP v hv _ ht⟩
  map_one' := by
    apply RestrictedProduct.ext
    intro v
    change P v (Multiplicative.ofAdd (algebraMap K (placeCompletion K v) 0)) = 1
    rw [map_zero, ofAdd_zero, map_one]
  map_mul' s t := by
    apply RestrictedProduct.ext
    intro v
    change P v (Multiplicative.ofAdd (algebraMap K (placeCompletion K v)
        (Multiplicative.toAdd s + Multiplicative.toAdd t))) =
      P v (Multiplicative.ofAdd (algebraMap K (placeCompletion K v) (Multiplicative.toAdd s))) *
        P v (Multiplicative.ofAdd (algebraMap K (placeCompletion K v) (Multiplicative.toAdd t)))
    rw [map_add, ofAdd_add, map_mul]

theorem localFamily_apply (P : ∀ v : NumberFieldPlace K,
      Multiplicative (placeCompletion K v) →* (D.localCocycle v).Extension)
    (hP : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n, ∀ t ∈ kpNumberFieldIntegralRings v,
      P v (Multiplicative.ofAdd t) ∈ D.liftedLevel v) (t : K) (v : NumberFieldPlace K) :
    localFamily D P hP (Multiplicative.ofAdd t) v =
      P v (Multiplicative.ofAdd (algebraMap K (placeCompletion K v) t)) := rfl

/-- The family of canonical upper unipotent lifts. -/
def upperFamily : Multiplicative K →* D.RestrictedLocalCovers :=
  localFamily D (localUpper D) fun v hv _ ht => localUpper_mem_liftedLevel D v hv ht

/-- The family of canonical lower unipotent lifts. -/
def lowerFamily : Multiplicative K →* D.RestrictedLocalCovers :=
  localFamily D (localLower D) fun v hv _ ht => localLower_mem_liftedLevel D v hv ht

/-- The rational Weyl word `u(a) ū(-a⁻¹) u(a)`. -/
def weylRat (a : Kˣ) : RationalGL K 2 :=
  upperTrans (Multiplicative.ofAdd (a : K)) *
    lowerTrans (Multiplicative.ofAdd (-((a⁻¹ : Kˣ) : K))) * upperTrans (Multiplicative.ofAdd (a : K))

omit [NumberField K] in
theorem coe_weylRat (a : Kˣ) :
    (weylRat a : Matrix (Fin 2) (Fin 2) K) = !![0, (a : K); -((a⁻¹ : Kˣ) : K), 0] := by
  rw [weylRat, Units.val_mul, Units.val_mul, upperTrans_apply, lowerTrans_apply, coe_upper,
    coe_lower, Matrix.mul_fin_two, Matrix.mul_fin_two]
  simp only [toAdd_ofAdd]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

omit [NumberField K] in
/-- `W(-c) W(1) = diag(c, c⁻¹)` over the field. -/
theorem weylRat_mul (c : Kˣ) : weylRat (-c) * weylRat 1 = diagonalMatrixUnits K ![c, c⁻¹] := by
  apply Units.ext
  rw [Units.val_mul, coe_weylRat, coe_weylRat, coe_diag, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The family of local Weyl words of a rational unit. -/
def weylFamily (a : Kˣ) : D.RestrictedLocalCovers :=
  upperFamily D (Multiplicative.ofAdd (a : K)) *
    lowerFamily D (Multiplicative.ofAdd (-((a⁻¹ : Kˣ) : K))) *
      upperFamily D (Multiplicative.ofAdd (a : K))

theorem weylFamily_apply (a : Kˣ) (v : NumberFieldPlace K) :
    weylFamily D a v =
      weylWord (D.localCocycle v) n (KPRankTwoGaussFactor.mapPlaceUnit v a) := by
  rw [weylWord_def _ n (degree_ne_zero v) coefficient_pow]
  change localUpper D v _ * localLower D v _ * localUpper D v _ = _
  rw [mul_assoc]
  congr 3
  change algebraMap K (placeCompletion K v) (-((a⁻¹ : Kˣ) : K)) =
    -(((KPRankTwoGaussFactor.mapPlaceUnit v a)⁻¹ : (placeCompletion K v)ˣ) : placeCompletion K v)
  rw [map_neg, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, map_inv₀]
  rfl

/-- The family of local lifts `f_v(c) = W(-c) W(1)` of `diag(c, c⁻¹)`. -/
def diagFamily (c : Kˣ) : D.RestrictedLocalCovers := weylFamily D (-c) * weylFamily D 1

theorem diagFamily_apply (c : Kˣ) (v : NumberFieldPlace K) :
    diagFamily D c v =
      diagLift (D.localCocycle v) n (KPRankTwoGaussFactor.mapPlaceUnit v c) := by
  change weylFamily D (-c) v * weylFamily D 1 v = _
  have hneg : KPRankTwoGaussFactor.mapPlaceUnit v (-c) = -KPRankTwoGaussFactor.mapPlaceUnit v c :=
    Units.ext (map_neg (algebraMap K (placeCompletion K v)) (c : K))
  rw [weylFamily_apply, weylFamily_apply, hneg, map_one]

section Weil

variable (hζ : (primitiveRoots n K).Nonempty)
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

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs
set_option hygiene false in
local notation "σ₀" => WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ 0 hc ρ hJ s hs hcoeff hTor

include hcoeff hTor in
/-- The rational lift at each place lies over the image of the rational matrix. -/
theorem rationalLift_right_apply (g : RationalGL K 2) (v : NumberFieldPlace K) :
    (σ₀ g).right v = Matrix.GeneralLinearGroup.map (algebraMap K (placeCompletion K v)) g := by
  rw [WeilHilbertSymbol.kpNumberFieldAdelicRationalLift_right, adelicLinearDiagonal_apply]
  rfl

include hcoeff hTor in
/-- The rational lift on upper unipotent matrices is the family of canonical local lifts. -/
theorem coverMap_upperFamily :
    (D₀).coverMap.comp (upperFamily (D₀)) = (σ₀).comp upperTrans := by
  refine hom_ext_of_right (D₀).cocycle n coefficient_pow field_nsmul_surjective' fun x => ?_
  apply RestrictedProduct.ext
  intro v
  change projection _ (localUpper (D₀) v (Multiplicative.ofAdd (algebraMap K (placeCompletion K v)
    (Multiplicative.toAdd x)))) = (σ₀ (upperTrans x)).right v
  rw [rationalLift_right_apply, projection_upperHom]
  apply Units.ext
  rw [coe_upper]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.map, coe_upper]

include hcoeff hTor in
/-- The rational lift on lower unipotent matrices is the family of canonical local lifts. -/
theorem coverMap_lowerFamily :
    (D₀).coverMap.comp (lowerFamily (D₀)) = (σ₀).comp lowerTrans := by
  refine hom_ext_of_right (D₀).cocycle n coefficient_pow field_nsmul_surjective' fun x => ?_
  apply RestrictedProduct.ext
  intro v
  change projection _ (localLower (D₀) v (Multiplicative.ofAdd (algebraMap K (placeCompletion K v)
    (Multiplicative.toAdd x)))) = (σ₀ (lowerTrans x)).right v
  rw [rationalLift_right_apply, projection_lowerHom]
  apply Units.ext
  rw [coe_lower]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.map, coe_lower]

include hcoeff hTor in
theorem coverMap_weylFamily (a : Kˣ) :
    (D₀).coverMap (weylFamily (D₀) a) = σ₀ (weylRat a) := by
  rw [weylFamily, weylRat, map_mul, map_mul, map_mul, map_mul]
  rw [show (D₀).coverMap (upperFamily (D₀) (Multiplicative.ofAdd (a : K))) =
      σ₀ (upperTrans (Multiplicative.ofAdd (a : K))) from
    DFunLike.congr_fun (coverMap_upperFamily hζ hc ρ hJ s hs hcoeff hTor) _,
    show (D₀).coverMap (lowerFamily (D₀) (Multiplicative.ofAdd (-((a⁻¹ : Kˣ) : K)))) =
      σ₀ (lowerTrans (Multiplicative.ofAdd (-((a⁻¹ : Kˣ) : K)))) from
    DFunLike.congr_fun (coverMap_lowerFamily hζ hc ρ hJ s hs hcoeff hTor) _]

include hcoeff hTor in
/-- The rational lift of `diag(c, c⁻¹)` is the image of the family of local lifts `f_v(c)`. -/
theorem coverMap_diagFamily (c : Kˣ) :
    (D₀).coverMap (diagFamily (D₀) c) = σ₀ (diagonalMatrixUnits K ![c, c⁻¹]) := by
  rw [diagFamily, map_mul, coverMap_weylFamily hζ hc ρ hJ s hs hcoeff hTor,
    coverMap_weylFamily hζ hc ρ hJ s hs hcoeff hTor, ← map_mul, weylRat_mul]

end Weil

end Langlands.KazhdanPatterson.KPRankTwoGaussExpansion
