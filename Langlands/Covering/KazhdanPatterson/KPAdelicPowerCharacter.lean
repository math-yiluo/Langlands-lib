import Langlands.Covering.KazhdanPatterson.KPEisensteinAdelicCoroot
import Langlands.Covering.KazhdanPatterson.KPLevelNormalizedCoroot
import Langlands.Global.HeckeCharacter

/-!
# Multiplicativity of the adelic power coroot

The local power-root words represent the adelic words in the restricted product.
The Hilbert-symbol defect vanishes on the power coroot.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter NumberField Langlands.Global KTheory
open Langlands.Geometry.Building.GeneralLinearParahoric (transvectionUnit coe_transvectionUnit)
open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open scoped RestrictedProduct

attribute [local instance] trivialCoefficientAction

universe u

variable {K A : Type u} [Field K] [NumberField K] [CommGroup A] {n : ℕ} [NeZero n] {r : ℕ}

local notation "V" => NumberFieldPlace K
local notation "F" => placeCompletion K
local notation "L" => adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
  (kpNumberFieldTamePlaces (K := K) n) r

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

private theorem inverseAdelicLinear_transvection {i j : Fin r} (hij : i ≠ j) (t : Adeles K) (v : V) :
    ((kpNumberFieldAdelicLinearHomeomorph n r).symm (transvectionUnit hij t)) v =
      transvectionUnit hij (completionAt v t) := by
  apply Units.ext
  apply Matrix.ext
  intro a b
  rw [inverseAdelicLinear_apply]
  change completionAt v ((transvectionUnit hij t : Matrix (Fin r) (Fin r) (Adeles K)) a b) =
    (transvectionUnit hij (completionAt v t) : Matrix (Fin r) (Fin r) (F v)) a b
  rw [coe_transvectionUnit, coe_transvectionUnit]
  simp only [Matrix.transvection, Matrix.add_apply, map_add, Matrix.one_apply, Matrix.single_apply]
  congr 1 <;> split <;> simp

variable (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
  (kpNumberFieldTamePlaces (K := K) n) r) A)

private def restrictedSection (g : Πʳ v : V, [GeneralLinear r (F v), L v]) :
    D.RestrictedLocalCovers :=
  ⟨fun v : V => sectionMap (D.localCocycle v) (g v),
    g.eventually.mono fun v hv => (D.mem_liftedLevel_iff v _).mpr ⟨rfl, hv⟩⟩

private theorem projection_coverMap_restrictedSection
    (g : Πʳ v : V, [GeneralLinear r (F v), L v]) :
    kpNumberFieldAdelicProjection D (D.coverMap (restrictedSection D g)) =
      kpNumberFieldAdelicLinearHomeomorph n r g := by
  rw [kpNumberFieldAdelicProjection_apply]
  congr 1

private def restrictedRootLift {i j : Fin r} (hij : i ≠ j) (t : Adeles K) :
    D.RestrictedLocalCovers :=
  restrictedSection D ((kpNumberFieldAdelicLinearHomeomorph n r).symm
    (transvectionUnit hij (algebraMap K (Adeles K) ((n : K)⁻¹) * t))) ^ n

private theorem coverMap_restrictedRootLift (hA : ∀ a : A, a ^ n = 1)
    {i j : Fin r} (hij : i ≠ j) (t : Adeles K) :
    D.coverMap (restrictedRootLift D hij t) = kpAdelicTransvectionLift D hij t := by
  rw [restrictedRootLift, map_pow, kpAdelicTransvectionLift,
    ← kpAdelicPowerOfLift_eq D hA, projection_coverMap_restrictedSection,
    ContinuousMulEquiv.apply_symm_apply]

private theorem restrictedRootLift_apply {i j : Fin r} (hij : i ≠ j) (t : Adeles K) (v : V) :
    restrictedRootLift D hij t v = kpLocalPowerRootLift (D.localCocycle v) n hij (completionAt v t) := by
  rw [restrictedRootLift, ← RestrictedProduct.evalMonoidHom_apply, map_pow]
  change sectionMap (D.localCocycle v)
      (((kpNumberFieldAdelicLinearHomeomorph n r).symm (transvectionUnit hij
        (algebraMap K (Adeles K) ((n : K)⁻¹) * t))) v) ^ n = _
  rw [inverseAdelicLinear_transvection, kpLocalPowerRootLift, map_mul]
  have hc : completionAt v (algebraMap K (Adeles K) ((n : K)⁻¹)) = (n : F v)⁻¹ := by
    change ((completionAt v).comp (algebraMap K (Adeles K))) ((n : K)⁻¹) = _
    rw [map_inv₀, map_natCast]
  rw [hc]

private def restrictedWeylRootLift {i j : Fin r} (hij : i ≠ j) (a : Ideles K) :
    D.RestrictedLocalCovers :=
  restrictedRootLift D hij (a : Adeles K) *
    (restrictedRootLift D hij.symm (-((a⁻¹ : Ideles K) : Adeles K)) *
      restrictedRootLift D hij (a : Adeles K))

private def restrictedCorootLift {i j : Fin r} (hij : i ≠ j) (a : Ideles K) :
    D.RestrictedLocalCovers :=
  restrictedWeylRootLift D hij a * restrictedWeylRootLift D hij (-1)

private theorem coverMap_restrictedCorootLift (hA : ∀ a : A, a ^ n = 1)
    {i j : Fin r} (hij : i ≠ j) (a : Ideles K) :
    D.coverMap (restrictedCorootLift D hij a) = kpAdelicCorootLift D hij a := by
  simp only [restrictedCorootLift, restrictedWeylRootLift, map_mul, coverMap_restrictedRootLift D hA,
    kpAdelicCorootLift, kpAdelicWeylRootLift]

private theorem restrictedWeylRootLift_apply {i j : Fin r} (hij : i ≠ j) (a : Ideles K) (v : V) :
    restrictedWeylRootLift D hij a v =
      kpLocalWeylRootLift (D.localCocycle v) n hij (Units.map (completionAt v).toMonoidHom a) := by
  change restrictedRootLift D hij (a : Adeles K) v *
    (restrictedRootLift D hij.symm (-((a⁻¹ : Ideles K) : Adeles K)) v *
      restrictedRootLift D hij (a : Adeles K) v) = _
  simp only [restrictedRootLift_apply, kpLocalWeylRootLift, map_neg, Units.coe_map, Units.coe_map_inv]
  rfl

private theorem restrictedCorootLift_apply {i j : Fin r} (hij : i ≠ j) (a : Ideles K) (v : V) :
    restrictedCorootLift D hij a v =
      kpLocalCorootLift (D.localCocycle v) n hij (Units.map (completionAt v).toMonoidHom a) := by
  change restrictedWeylRootLift D hij a v * restrictedWeylRootLift D hij (-1) v = _
  have h : Units.map (completionAt v).toMonoidHom (-1 : Ideles K) = -1 :=
    Units.map_neg_one (completionAt v)
  rw [restrictedWeylRootLift_apply, restrictedWeylRootLift_apply, kpLocalCorootLift, h]

/-- The adelic signed Weyl word has a restricted representative given by the signed
Weyl word at every completion. -/
theorem exists_kpAdelicWeylRootLift_family (hA : ∀ a : A, a ^ n = 1)
    {i j : Fin r} (hij : i ≠ j) (a : Ideles K) :
    ∃ x : D.RestrictedLocalCovers, D.coverMap x = kpAdelicWeylRootLift D hij a ∧
      ∀ v : V, x v = kpLocalWeylRootLift (D.localCocycle v) n hij
        (Units.map ((RestrictedProduct.evalRingHom F v).comp
          (kpNumberFieldAdeleEquiv (K := K)).symm.toRingHom).toMonoidHom a) := by
  refine ⟨restrictedWeylRootLift D hij a, ?_, restrictedWeylRootLift_apply D hij a⟩
  simp only [restrictedWeylRootLift, map_mul, coverMap_restrictedRootLift D hA, kpAdelicWeylRootLift]

/-- The adelic coroot has a restricted representative given by the canonical coroot word
at every place. -/
theorem exists_kpAdelicCorootLift_family (hA : ∀ a : A, a ^ n = 1)
    {i j : Fin r} (hij : i ≠ j) (a : Ideles K) :
    ∃ x : D.RestrictedLocalCovers, D.coverMap x = kpAdelicCorootLift D hij a ∧
      ∀ v : V, x v = kpLocalCorootLift (D.localCocycle v) n hij
        (Units.map ((RestrictedProduct.evalRingHom F v).comp
          (kpNumberFieldAdeleEquiv (K := K)).symm.toRingHom).toMonoidHom a) :=
  ⟨restrictedCorootLift D hij a, coverMap_restrictedCorootLift D hA hij a,
    restrictedCorootLift_apply D hij a⟩

private theorem adelicPowerCoroot_mul (c : ℤ) (hA : ∀ a : A, a ^ n = 1)
    {i j : Fin r} (hij : i ≠ j)
    (hlocal : ∀ (v : V) (x y : (F v)ˣ),
      kpLocalCorootLift (D.localCocycle v) n hij ((x * y) ^ n) =
        kpLocalCorootLift (D.localCocycle v) n hij (x ^ n) *
          kpLocalCorootLift (D.localCocycle v) n hij (y ^ n))
    (a b : Ideles K) :
    kpAdelicPowerCoroot D c hij (a * b) = kpAdelicPowerCoroot D c hij a * kpAdelicPowerCoroot D c hij b := by
  apply Subtype.ext
  change kpAdelicCorootLift D hij ((a * b) ^ n) =
    kpAdelicCorootLift D hij (a ^ n) * kpAdelicCorootLift D hij (b ^ n)
  simp only [← coverMap_restrictedCorootLift D hA, ← map_mul]
  apply congrArg D.coverMap
  apply RestrictedProduct.ext
  intro v
  change restrictedCorootLift D hij ((a * b) ^ n) v =
    restrictedCorootLift D hij (a ^ n) v * restrictedCorootLift D hij (b ^ n) v
  simp only [restrictedCorootLift_apply, map_pow, map_mul, hlocal]

namespace WeilHilbertSymbol

variable (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)
  (hc : ∀ v : NumberFieldPlace K, (typeASteinbergProjection r (placeCompletion K v)).ker ≤
    Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
  (ρ : ∀ v : NumberFieldPlace K, (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : NumberFieldPlace K, Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ (v : NumberFieldPlace K) (α : TypeARoot (r + 1)) (a b : (placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ v a b)⁻¹)

local notation "D₀" => kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

omit [NumberField K] [NeZero n] in
private theorem rootsOfUnity_pow_degree (a : rootsOfUnity n K) : a ^ n = 1 :=
  Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)

include hcoeff in
private theorem powerCoroot_mul {i j : Fin r} (hij : i ≠ j) (a b : Ideles K) :
    kpAdelicPowerCoroot D₀ c hij (a * b) =
      kpAdelicPowerCoroot D₀ c hij a * kpAdelicPowerCoroot D₀ c hij b := by
  apply adelicPowerCoroot_mul D₀ c rootsOfUnity_pow_degree hij _ a b
  intro v x y
  have hn : (n : F v) ≠ 0 := by
    let f := (completionAt v).comp (algebraMap K (Adeles K))
    rw [← map_natCast f]
    exact (map_ne_zero f).mpr (Nat.cast_ne_zero.mpr (NeZero.ne n))
  have h := kpLevelNormalizedCorootLift_defect (hc v) (ρ v) (s v)
    (kpNumberFieldPlacePairing hζ v) c hn rootsOfUnity_pow_degree hij (x ^ n) (y ^ n)
  rw [hcoeff, map_pow (kpNumberFieldPlacePairing hζ v (x ^ n)), rootsOfUnity_pow_degree,
    inv_one, map_one] at h
  rw [mul_pow]
  exact (mul_inv_eq_one.mp h).symm

/-- In the Hilbert-symbol cover the power coroot is a homomorphism on the idele group. -/
def kpAdelicPowerCorootHom {i j : Fin r} (hij : i ≠ j) :
    Ideles K →* kpPowerCenterPreimage D₀ c where
  toFun := kpAdelicPowerCoroot D₀ c hij
  map_one' := by
    have h := powerCoroot_mul hζ c hc ρ hJ s hs hcoeff hij 1 1
    rw [one_mul] at h
    exact mul_eq_left.mp h.symm
  map_mul' := powerCoroot_mul hζ c hc ρ hJ s hs hcoeff hij

section HeckeCharacter

variable [∀ v, TopologicalSpace
    ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension]
  [∀ v, IsTopologicalGroup
    ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).liftedLevel v :
    Set ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v)))
  (σ : RationalGL K r →* (kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection (kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs)
    (σ γ) = AdelicGL.rational K r γ)
  (ε : rootsOfUnity n K →* ℂˣ)

/-- Evaluating the inducing character on the power coroot descends to an idele-class character. -/
def kpAdelicPowerHeckeCharacter (ω : kpPowerCenterPreimage D₀ c →* ℂˣ)
    (hω : IsKPEisensteinCharacter D₀ c σ ε ω) {i j : Fin r} (hij : i ≠ j) : HeckeCharacter K := by
  letI := RestrictedProductCocycleData.adelicTopology D₀
  let χ : Ideles K →ₜ* ℂˣ :=
    ⟨ω.comp (kpAdelicPowerCorootHom hζ c hc ρ hJ s hs hcoeff hij),
      hω.1.comp (continuous_kpAdelicPowerCoroot D₀ c hOpen hπ rootsOfUnity_pow_degree hij)⟩
  refine HeckeCharacter.ofIdeleCharacter χ ?_
  intro a
  change ω (kpAdelicPowerCoroot D₀ c hij (diagonalUnits K a)) = 1
  apply hω.2.2 (fun k => if k = i then a ^ n else if k = j then (a ^ n)⁻¹ else 1)
  change kpAdelicCorootLift D₀ hij ((diagonalUnits K a) ^ n) = _
  rw [← map_pow]
  exact kpAdelicCorootLift_rational D₀ rootsOfUnity_pow_degree σ hσ hij (a ^ n)

@[simp]
theorem kpAdelicPowerHeckeCharacter_class (ω : kpPowerCenterPreimage D₀ c →* ℂˣ)
    (hω : IsKPEisensteinCharacter D₀ c σ ε ω) {i j : Fin r} (hij : i ≠ j) (a : Ideles K) :
    kpAdelicPowerHeckeCharacter hζ c hc ρ hJ s hs hcoeff hOpen hπ σ hσ ε ω hω hij
        (ideleClassMap K a) = ω (kpAdelicPowerCoroot D₀ c hij a) := rfl

end HeckeCharacter

end WeilHilbertSymbol

end Langlands.KazhdanPatterson
