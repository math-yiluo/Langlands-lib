import Langlands.Covering.KazhdanPatterson.KPHeckeOrbitalDescent
import Langlands.Covering.KazhdanPatterson.KPTraceComparisonStatement
import Langlands.BaseChange.CyclicInductionGaloisCompatibility
import Langlands.BaseChange.CentralScalarTranslation
import Langlands.BaseChange.GeneralLinearConjugationInduction

/-! # The common centralizer quotient for regular star orbits -/

noncomputable section
set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory QuotientIntegration BaseChange
open JacquetLanglands (IsRegularSemisimple IsRegularElliptic)
open NormalizedTwoCocycle.Extension (projection projection_sectionMap sectionMap)
open TraceFormula (orbitalIntegral twistedCentralizer)

attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace

section Measure

variable {G : Type*} [Group G] [TopologicalSpace G] {T U : Subgroup G}

/-- Use the identical Borel measure on a left quotient after identifying the
subgroups. In particular no rescaling of the orbital integrals occurs. -/
def transportOrbitalMeasure (e : T = U) (ν : Measure (LeftQuotient T)) :
    Measure (LeftQuotient U) := e ▸ ν

theorem transportOrbitalMeasure_regular (e : T = U) {ν : Measure (LeftQuotient T)}
    (hν : ν.Regular) : (transportOrbitalMeasure e ν).Regular := by
  subst U
  exact hν

theorem transportOrbitalMeasure_right [IsTopologicalGroup G] (e : T = U)
    {ν : Measure (LeftQuotient T)} (hν : ∀ g, MeasurePreserving (rightTranslate T g) ν ν) :
    ∀ g, MeasurePreserving (rightTranslate U g) (transportOrbitalMeasure e ν)
      (transportOrbitalMeasure e ν) := by
  subst U
  exact hν

theorem coverOrbitalIntegral_transport {A : Type*} [CommGroup A] (σ : CentralTwoCocycle G A)
    {x y : G} (e : twistedCentralizer (MonoidHom.id G) x = twistedCentralizer (MonoidHom.id G) y)
    (δ : σ.Extension) (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) x)))
    (f : σ.Extension → ℂ) :
    coverOrbitalIntegral σ y δ (transportOrbitalMeasure e ν) f = coverOrbitalIntegral σ x δ ν f := by
  let I := fun (S : Subgroup G) (μ : Measure (LeftQuotient S)) =>
    ∫ q, f ((sectionMap σ (Quotient.out q))⁻¹ * δ * sectionMap σ (Quotient.out q)) ∂μ
  have h (S S' : Subgroup G) (hS : S = S') (μ : Measure (LeftQuotient S)) :
      I S' (transportOrbitalMeasure hS μ) = I S μ := by
    subst S'
    rfl
  exact h _ _ e ν

theorem coverOrbitalIntegral_center_mul {A : Type*} [CommGroup A] (σ : CentralTwoCocycle G A)
    (x : G) (z : Subgroup.center σ.Extension) (δ : σ.Extension)
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) x)))
    (f : σ.Extension → ℂ) (b : ℂ) (hf : ∀ g, f (z.val * g) = b * f g) :
    coverOrbitalIntegral σ x (z.val * δ) ν f = b * coverOrbitalIntegral σ x δ ν f := by
  unfold coverOrbitalIntegral
  rw [← integral_const_mul]
  apply integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  rw [← mul_assoc, Subgroup.mem_center_iff.mp z.property, mul_assoc z.val, mul_assoc z.val, hf]

end Measure

theorem glCentralizer_pow_of_regular {F : Type*} [Field F] {r n : ℕ}
    {x : GeneralLinear r F} (hx : IsRegularSemisimple (x ^ n)) :
    glCentralizer (x ^ n) = glCentralizer x := by
  ext g
  constructor
  · intro hg
    have h : x ∈ glCentralizer (x ^ n) := by
      rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff]
      exact (Commute.refl x).pow_right n
    rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff]
    exact commute_of_mem_glCentralizer_of_isRegularSemisimple hx hg h
  · rw [glCentralizer_eq_centralizer, glCentralizer_eq_centralizer,
      Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff]
    exact fun hg => (show Commute g x from hg).pow_right n

section Star

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {r n : ℕ} (hn : (n : F) ≠ 0)
    (K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)

local notation "σ" => K.pointwiseMul (determinantTwist H c)
local notation "starLift" => kpTwistedStarMap hn K H c

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem projection_central_scalar (z : Subgroup.center (σ).Extension) :
    ∃ a : Fˣ, GeneralLinear.scalar a = projection σ z.val := by
  change projection σ z.val ∈ (GeneralLinear.scalar (n := r)).range
  rw [GeneralLinear.scalar, ← Matrix.GeneralLinearGroup.center_eq_range_scalar]
  apply Subgroup.mem_center_iff.mpr
  intro g
  simpa only [map_mul, projection_sectionMap] using
    congrArg (projection σ) (Subgroup.mem_center_iff.mp z.property (sectionMap σ g))

theorem regular_center_mul_star {x : GeneralLinear r F} (hx : IsRegularSemisimple (x ^ n))
    (z : Subgroup.center (σ).Extension) :
    IsRegularSemisimple (projection σ (z.val * starLift x)) := by
  obtain ⟨a, ha⟩ := projection_central_scalar K H c z
  rw [map_mul, projection_kpTwistedStarMap, ← ha]
  exact isRegularSemisimple_scalar_mul hx a

theorem kpWeylDiscriminantFactor_center_mul_star (x : GeneralLinear r F)
    (z : Subgroup.center (σ).Extension) :
    kpWeylDiscriminantFactor (projection σ (z.val * starLift x)) =
      kpWeylDiscriminantFactor (x ^ n) := by
  obtain ⟨a, ha⟩ := projection_central_scalar K H c z
  rw [map_mul, projection_kpTwistedStarMap, ← ha, kpWeylDiscriminantFactor,
    weylDiscriminant_scalar_mul]
  rfl

theorem glCentralizer_center_mul_star {x : GeneralLinear r F} (hx : IsRegularSemisimple (x ^ n))
    (z : Subgroup.center (σ).Extension) :
    glCentralizer (projection σ (z.val * starLift x)) = glCentralizer x := by
  rw [map_mul, projection_kpTwistedStarMap, ← glCentralizer_pow_of_regular hx]
  ext g
  have hz : g * projection σ z.val = projection σ z.val * g := by
    simpa only [map_mul, projection_sectionMap] using
      congrArg (projection σ) (Subgroup.mem_center_iff.mp z.property (sectionMap σ g))
  rw [glCentralizer_eq_centralizer, glCentralizer_eq_centralizer,
    Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff,
    ← mul_assoc, hz, mul_assoc, mul_assoc, mul_left_cancel_iff]

theorem good_center_mul_star {x : GeneralLinear r F} (hx : IsRegularSemisimple (x ^ n))
    (z : Subgroup.center (σ).Extension) :
    ∀ g ∈ glCentralizer (projection σ (z.val * starLift x)),
      Commute (sectionMap σ g) (z.val * starLift x) := by
  rw [glCentralizer_center_mul_star hn K H c hx z]
  intro g hg
  apply (show Commute (sectionMap σ g) z.val from Subgroup.mem_center_iff.mp z.property _).mul_right
  apply commute_kpTwistedStarMap_of_commute_projection
  rw [projection_sectionMap]
  rwa [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff] at hg

theorem HasVanishingNonEllipticCoverOrbitalIntegrals.center_mul_star
    {f : (σ).Extension → ℂ} (hf : HasVanishingNonEllipticCoverOrbitalIntegrals σ f)
    {x : GeneralLinear r F} (hx : IsRegularSemisimple (x ^ n)) (z : Subgroup.center (σ).Extension)
    (hne : ¬ IsRegularElliptic (projection σ (z.val * starLift x)))
    (ν : Measure (LeftQuotient (glCentralizer x))) (hν : ν.Regular)
    (hr : ∀ g, MeasurePreserving (rightTranslate (glCentralizer x) g) ν ν) :
    coverOrbitalIntegral σ x (z.val * starLift x) ν f = 0 := by
  let e := (glCentralizer_center_mul_star hn K H c hx z).symm
  rw [← coverOrbitalIntegral_transport σ e]
  exact hf _ (regular_center_mul_star hn K H c hx z) hne (good_center_mul_star hn K H c hx z)
    _ (transportOrbitalMeasure_regular e hν) (transportOrbitalMeasure_right e hr)

theorem KPHeckeIntegralIdentity.center_mul_star
    {φ : GeneralLinear r F → ℂ} {φt : (σ).Extension → ℂ} {x : GeneralLinear r F}
    (h : KPHeckeIntegralIdentity σ φ φt x (starLift x)) (hx : IsRegularSemisimple (x ^ n))
    (z : Subgroup.center (σ).Extension) (b : ℂ) (ht : ∀ g, φt (z.val * g) = b * φt g)
    (ν : Measure (LeftQuotient (glCentralizer (projection σ (z.val * starLift x)))))
    (hν : ν.Regular) (hr : ∀ g, MeasurePreserving
      (rightTranslate (glCentralizer (projection σ (z.val * starLift x))) g) ν ν) :
    (kpWeylDiscriminantFactor (projection σ (z.val * starLift x)) : ℂ) *
        coverOrbitalIntegral σ (projection σ (z.val * starLift x)) (z.val * starLift x) ν φt =
      b * ((kpWeylDiscriminantFactor x : ℂ) * orbitalIntegral x
        (transportOrbitalMeasure (glCentralizer_center_mul_star hn K H c hx z) ν) φ) := by
  let e := glCentralizer_center_mul_star hn K H c hx z
  rw [kpWeylDiscriminantFactor_center_mul_star, ← coverOrbitalIntegral_transport σ e,
    coverOrbitalIntegral_center_mul σ _ z _ _ φt b ht,
    mul_left_comm, h _ (transportOrbitalMeasure_regular e hν) (transportOrbitalMeasure_right e hr)]

end Star

end Langlands.KazhdanPatterson
