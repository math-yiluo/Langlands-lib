import Langlands.Covering.KazhdanPatterson.KPMaximalAbelianSphericalFactors
import Langlands.Covering.KazhdanPatterson.KPAdelicLocalPower
import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalizationLocalRootPower
import Langlands.KTheory.MilnorK2Laws

/-! # The adelic root power element is the power coroot lift -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter NumberField Langlands.Global KTheory
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open scoped RestrictedProduct commutatorElement

attribute [local instance] trivialCoefficientAction

universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}

local notation "V" => NumberFieldPlace K
local notation "F" => KTheory.placeCompletion K
local notation "L" => adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
  (kpNumberFieldTamePlaces (K := K) n) r

/-- Evaluation of an adele at a place. -/
private def completionAt (v : V) : Adeles K →+* F v :=
  (RestrictedProduct.evalRingHom F v).comp (kpNumberFieldAdeleEquiv (K := K)).symm.toRingHom

private theorem inverseAdelicLinear_apply (g : AdelicGL K r) (v : V) (a b : Fin r) :
    ((kpNumberFieldAdelicLinearHomeomorph n r).symm g) v a b = completionAt v (g a b) := by
  have h := kpNumberFieldAdelicLinearHomeomorph_apply n r
    ((kpNumberFieldAdelicLinearHomeomorph n r).symm g) a b
  rw [ContinuousMulEquiv.apply_symm_apply] at h
  have h' := congrArg (fun x : Adeles K => (kpNumberFieldAdeleEquiv (K := K)).symm x v) h.symm
  change _ = (kpNumberFieldAdeleEquiv (K := K)).symm (g a b) v
  simpa only [RingEquiv.symm_apply_apply, adelicLinearOfRestricted_apply] using h'

/-- If an element of the adelic cover lies over the sign matrix at `i`, then at every place the
local coordinate of its projection is the local sign matrix. -/
theorem kpSignMatrix_coordinate_of_adelicProjection_eq {A : Type*} [CommGroup A]
    (D : RestrictedProductCocycleData L A) {x : D.cocycle.Extension} {i : Fin r}
    (hx : kpNumberFieldAdelicProjection D x = kpSignMatrix K i) (v : V) :
    x.right v = diagonalUnits (Pi.mulSingle i (-1)) := by
  classical
  have hr : x.right = (kpNumberFieldAdelicLinearHomeomorph n r).symm (kpSignMatrix K i) := by
    rw [← hx, kpNumberFieldAdelicProjection_apply, ContinuousMulEquiv.symm_apply_apply]
  apply Units.ext
  apply Matrix.ext
  intro a b
  rw [hr, inverseAdelicLinear_apply, GeneralLinear.Iwasawa.diagonalUnits_val, kpSignMatrix,
    GroupScheme.GeneralLinear.diagonalMatrixUnits_val]
  by_cases hab : a = b
  · subst b
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    by_cases hai : a = i
    · subst a
      rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same, Units.val_neg, Units.val_one, map_neg,
        map_one, Units.val_neg, Units.val_one]
    · rw [Pi.mulSingle_eq_of_ne hai, Pi.mulSingle_eq_of_ne hai, Units.val_one, map_one,
        Units.val_one]
  · rw [Matrix.diagonal_apply_ne _ hab, Matrix.diagonal_apply_ne _ hab, map_zero]

namespace WeilHilbertSymbol

variable (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)
  (hc : ∀ v : NumberFieldPlace K, (typeASteinbergProjection r (KTheory.placeCompletion K v)).ker ≤
    Subgroup.center (TypeASteinbergGroup r (KTheory.placeCompletion K v)))
  (ρ : ∀ v : NumberFieldPlace K,
    (typeASteinbergProjection r (KTheory.placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (KTheory.placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ (v : NumberFieldPlace K) (α : TypeARoot (r + 1)) (a b : (KTheory.placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ v a b)⁻¹)

local notation "D₀" => kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
local notation "Q" => kpNumberFieldLocalBruhatCocycle hζ c hc ρ
local notation "e" => kpNumberFieldLocalBruhatEquiv hζ c hc ρ hJ s hs

private theorem degree_ne_zero (v : V) : (n : F v) ≠ 0 := by
  intro h
  have hn : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  apply hn
  apply (algebraMap K (F v)).injective
  rw [map_natCast, map_zero, h]

omit [NumberField K] [NeZero n] in
private theorem coefficient_pow (a : rootsOfUnity n K) : a ^ n = 1 :=
  Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)

/-- The place pairing satisfies `H(a, -a) = 1`. -/
theorem kpNumberFieldPlacePairing_neg_self (v : V) (a : (F v)ˣ) :
    kpNumberFieldPlacePairing hζ v a (-a) = 1 := by
  rw [kpNumberFieldPlacePairing_apply, (placeSteinbergSymbol hζ v).swap, SteinbergSymbol.neg_self,
    inv_one]

private theorem placePairing_skew (v : V) (a b : (F v)ˣ) :
    (kpNumberFieldPlacePairing hζ v)⁻¹ a b * (kpNumberFieldPlacePairing hζ v)⁻¹ b a = 1 := by
  change (kpNumberFieldPlacePairing hζ v a b)⁻¹ * (kpNumberFieldPlacePairing hζ v b a)⁻¹ = 1
  rw [kpNumberFieldPlacePairing_swap hζ v a b, inv_inv, inv_mul_cancel]

/-- The change to normalized Bruhat coordinates at a place lies over the identity. -/
theorem kpNumberFieldLocalBruhatEquiv_right (v : V) (z : ((D₀).localCocycle v).Extension) :
    (e v z).right = z.right :=
  kpLevelNormalizedBruhatEquiv_right (hc v) (ρ v) (s v) (degree_ne_zero v) coefficient_pow
    (kpNumberFieldPlacePairing hζ v) c z

include hcoeff in
/-- **Local root power.** At every place, for the canonical coroot word `m` at `a` and any `y`
over the sign matrix at `i`, `m ^ n * ⁅m, y⁆ ^ (n choose 2)` is the canonical coroot word at
`a ^ n`. -/
theorem kpLocalCorootLift_rootPower (v : V) {i j : Fin r} (hij : i ≠ j) (a : (F v)ˣ)
    {y : ((D₀).localCocycle v).Extension}
    (hy : y.right = diagonalUnits (Pi.mulSingle i (-1))) :
    kpLocalCorootLift ((D₀).localCocycle v) n hij a ^ n *
        ⁅kpLocalCorootLift ((D₀).localCocycle v) n hij a, y⁆ ^ n.choose 2 =
      kpLocalCorootLift ((D₀).localCocycle v) n hij (a ^ n) := by
  apply (e v).injective
  rw [map_mul, map_pow, map_pow, map_commutatorElement]
  have hpow := kpLevelNormalizedBruhatEquiv_powerCoroot (hc v) (ρ v) (s v) (degree_ne_zero v)
    coefficient_pow (kpNumberFieldPlacePairing hζ v) c (hcoeff v) (placePairing_skew hζ v) hij a
  change _ = e v (kpLocalCorootLift ((D₀).localCocycle v) n hij (a ^ n))
  rw [show e v (kpLocalCorootLift ((D₀).localCocycle v) n hij (a ^ n)) =
    sectionMap (Q v) (diagonalUnits (kpRootDiagonal i j a ^ n)) from hpow]
  have hx : (e v (kpLocalCorootLift ((D₀).localCocycle v) n hij a)).right =
      diagonalUnits (kpRootDiagonal i j a) :=
    (kpNumberFieldLocalBruhatEquiv_right hζ c hc ρ hJ s hs v _).trans
      (projection_kpLocalCorootLift ((D₀).localCocycle v) (degree_ne_zero v) hij a)
  have hy' : (e v y).right = diagonalUnits (Pi.mulSingle i (-1)) :=
    (kpNumberFieldLocalBruhatEquiv_right hζ c hc ρ hJ s hs v y).trans hy
  exact kpDiagonalCover_rootPower_kpRootDiagonal (Q v) diagonalUnits
    (kpNumberFieldPlacePairing hζ v) c
    (kpNumberFieldLocalBruhatCocycle_diagonal hζ c hc ρ hcoeff v)
    (fun a b => kpNumberFieldPlacePairing_swap hζ v a b)
    (kpNumberFieldPlacePairing_neg_self hζ v) coefficient_pow hij a hx hy'

include hcoeff in
/-- **The root power element is the power coroot lift.** For every idele `x` and `i ≠ j`, the
element `m ^ n * ⁅m, m'⁆ ^ (n(n-1)/2)`, for lifts `m` of the coroot matrix at `x` and `m'` of
the sign matrix at `i`, is the canonical adelic coroot word at `x ^ n`. -/
theorem kpRootPowerLift_eq_kpAdelicCorootLift {i j : Fin r} (hij : i ≠ j) (x : Ideles K) :
    kpRootPowerLift D₀ (kpSignMatrix K i) (kpCorootMatrix i j x) =
      kpAdelicCorootLift D₀ hij (x ^ n) := by
  classical
  obtain ⟨f, hf, hfv⟩ := exists_kpAdelicCorootLift_family D₀ coefficient_pow hij x
  obtain ⟨f', hf', hf'v⟩ := exists_kpAdelicCorootLift_family D₀ coefficient_pow hij (x ^ n)
  obtain ⟨m', hm'⟩ := kpNumberFieldAdelicProjection_surjective D₀ (kpSignMatrix K i)
  obtain ⟨g, rfl⟩ := (D₀).coverMap_surjective m'
  have hp : kpNumberFieldAdelicProjection D₀ (kpAdelicCorootLift D₀ hij x) =
      kpCorootMatrix i j x := by
    rw [kpAdelicCorootLift_projects, kpCorootMatrix, MonoidHom.comp_apply]
    congr 1
    funext k
    rw [kpCorootTuple_apply, Pi.mul_apply]
    by_cases hi : k = i
    · subst k
      simp [kpAdelicCorootCoordinates, hij]
    · by_cases hj : k = j
      · subst k
        simp [kpAdelicCorootCoordinates, hi]
      · simp [kpAdelicCorootCoordinates, hi, hj]
  rw [← hp, ← hm', kpRootPowerLift_eq D₀ coefficient_pow, ← hf, ← hf', ← Nat.choose_two_right,
    ← map_pow, ← map_commutatorElement, ← map_pow, ← map_mul]
  congr 1
  apply RestrictedProduct.ext
  intro v
  change RestrictedProduct.evalMonoidHom _ v (f ^ n * ⁅f, g⁆ ^ n.choose 2) =
    RestrictedProduct.evalMonoidHom _ v f'
  rw [map_mul, map_pow, map_pow, map_commutatorElement]
  simp only [RestrictedProduct.evalMonoidHom_apply]
  rw [hfv v, hf'v v, map_pow]
  apply kpLocalCorootLift_rootPower hζ c hc ρ hJ s hs hcoeff v hij
  exact kpSignMatrix_coordinate_of_adelicProjection_eq D₀ hm' v

end WeilHilbertSymbol

end Langlands.KazhdanPatterson
