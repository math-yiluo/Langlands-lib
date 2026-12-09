import Langlands.Covering.KazhdanPatterson.KPSupportedCorootCoefficient
import Langlands.Covering.KazhdanPatterson.KPAdelicPowerLiftComparison
import Langlands.Covering.KazhdanPatterson.KPEisensteinFlatCenterCharacter
import Langlands.Covering.KazhdanPatterson.KPEisensteinSeriesBasicProperties
import Langlands.Covering.GenuineBorelRightTranslation

/-! # The finite coroot coefficient sum of a section on a simple root divisor -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.WeilHilbertSymbol

open Filter NumberField IsDedekindDomain KTheory KummerTheory Langlands.Global
open GlobalClassFieldTheory.ClassFieldAxiom
open Langlands.Covering.GenuineAutomorphic
open PrimitiveAdelicHeight
open NormalizedTwoCocycle.Extension (inl projection)
open scoped NNReal

attribute [local instance] trivialCoefficientAction

universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)
  (hc : ∀ v : NumberFieldPlace K, (typeASteinbergProjection r (placeCompletion K v)).ker ≤
    Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
  (ρ : ∀ v : NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)

local notation "D₀" => kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
local notation "E" => NormalizedTwoCocycle.Extension (RestrictedProductCocycleData.cocycle D₀)
local notation "p" => kpNumberFieldAdelicProjection D₀
local notation "e" => _root_.IdeleGroup.equivAdeleRingUnits (K := K)
local notation "normCharacter" => HeckeCharacter.onIdeles (HeckeCharacter.normPower K 1)

omit [NumberField K] [NeZero n] in
private theorem coefficient_pow (a : rootsOfUnity n K) : a ^ n = 1 :=
  Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)

private theorem simplePowerCoroot_halfModulus {i j : Fin r} (hij : i ≠ j)
    (hij' : j.val = i.val + 1) (a : Ideles K) :
    let m := kpAdelicPowerCoroot D₀ c hij a
    (borelHalfModulus p ⟨m, kpPowerCenterPreimage_le_borelPreimage D₀ c m.2⟩ : ℂ) =
      (normCharacter (a ^ n) : ℂ) := by
  intro m
  have hp : p (m : E) =
      GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K)
        (kpAdelicCorootCoordinates i j (a ^ n)) :=
    kpAdelicCorootLift_projects D₀ hij (a ^ n)
  rw [borelHalfModulus_of_map_eq_diagonal _ hp, HeckeCharacter.normPower_onIdeles,
    Complex.cpow_one]
  let t := (((IdeleAbsoluteValue.full K (a ^ n) : ℝ≥0) : ℝ))
  have hpos : 0 < t := IdeleAbsoluteValue.full_pos K (a ^ n)
  have hprod :
      (∏ k : Fin r, ((IdeleAbsoluteValue.full K (kpAdelicCorootCoordinates i j (a ^ n) k) :
        ℝ≥0) : ℝ) ^ borelRho r k) = t ^ borelRho r i * t⁻¹ ^ borelRho r j := by
    classical
    calc
      _ = ∏ k : Fin r, ((if k = i then t ^ borelRho r i else 1) *
          (if k = j then t⁻¹ ^ borelRho r j else 1)) := by
        apply Finset.prod_congr rfl
        intro k _
        by_cases hi : k = i
        · subst k
          simp only [kpAdelicCorootCoordinates, eq_self, ite_true, ite_eq_right hij, mul_one, t]
        by_cases hj : k = j
        · subst k
          simp only [kpAdelicCorootCoordinates, ite_eq_right hij.symm, eq_self, ite_true, map_inv,
            Units.val_inv_eq_inv_val, NNReal.coe_inv, one_mul, t]
        simp only [kpAdelicCorootCoordinates, ite_eq_right hi, ite_eq_right hj, map_one, Units.val_one,
          NNReal.coe_one, Real.one_rpow, mul_one]
      _ = _ := by
        rw [Finset.prod_mul_distrib]
        simp only [Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  rw [hprod, Real.inv_rpow hpos.le, ← div_eq_mul_inv, ← Real.rpow_sub hpos,
    borelRho_sub_of_succ r hij', Real.rpow_one]

variable [∀ v, TopologicalSpace
    ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension]
  [∀ v, IsTopologicalGroup
    ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite,
    IsOpen ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).liftedLevel v :
      Set ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph
    (projection ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v)))
  (σ : RationalGL K r →* (kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection (kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs)
    (σ γ) = AdelicGL.rational K r γ)

/-- On the divisor of a simple root, the norm-weighted coroot coefficients of a
flat inducing section sum over supported power classes to the section value
times the cardinality of the supported principal classes. -/
def KPDivisorSectionCoefficientStatement : Prop :=
  (∀ v : NumberFieldPlace K, ∀ (α : TypeARoot (r + 1)) (a b : (placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ v a b)⁻¹) →
  ∀ (hn : 1 < n) (ε : rootsOfUnity n K →* ℂˣ), Function.Injective ε →
  ∀ (ω : kpPowerCenterPreimage D₀ c →* ℂˣ), IsKPEisensteinCharacter D₀ c σ ε ω →
  ∀ {i j : Fin r} (hij : j.val = i.val + 1), ∀ (χ : HeckeCharacter K),
    IsKPRootPowerHeckeCharacter D₀ c ω i j χ →
  ∀ f ∈ kpEisensteinSections D₀ c σ hOpen hπ coefficient_pow hσ ω, ∀ ν : Fin r → ℂ,
    (∀ x : Ideles K, (χ.onIdeles x : ℂ) *
      (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ ((n : ℂ) * (ν i - ν j)) = 1) →
  ∀ (g : E) (seed : Finset (HeightOneSpectrum (𝓞 K))),
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)), seed ⊆ S ∧
      (∀ v ∉ S, Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n) ∧
      let φ := flatBorelFamily p f ν
      let d : ℕ+ := ⟨n, by omega⟩
      let U := supportedRootIdeles K S
      let H := supportedIdelePowerLocalUnitSubgroup (K := K) d S ∅
      ∃ (hne : i ≠ j) (coef : SupportedRootClasses K d S → ℂ),
        (∀ x y : E, y ∈ (D₀).liftedLevelAway (kpRootLevelPlaces S) → φ (x * y * g) = φ (x * g)) ∧
        (∀ a : U, coef (QuotientGroup.mk' H a) =
          ((normCharacter (e (a : IdeleGroup K)))⁻¹ : ℂˣ) *
            φ (kpAdelicCorootLift D₀ hne (e (a : IdeleGroup K)) * g)) ∧
        ∑ᶠ x, coef x = (n : ℂ) ^ totalPlaceCard (K := K) S * φ g

theorem kpDivisorSectionCoefficient :
    KPDivisorSectionCoefficientStatement hζ c hc ρ hJ s hs hOpen hπ σ hσ := by
  intro hcoeff hn ε hεin ω hω i j hij χ hχ f hf ν hdiv g seed
  classical
  let := (D₀).adelicTopology
  let := (D₀).adelic_isTopologicalGroup hOpen
  let φ := flatBorelFamily p f ν
  let ψ : E → ℂ := fun x => φ (x * g)
  let ω' := kpEisensteinTwist D₀ c ν ω
  let U := kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ coefficient_pow hσ
  have hne : i ≠ j := by
    rintro rfl
    omega
  have hφ : φ ∈ kpEisensteinSections D₀ c σ hOpen hπ coefficient_pow hσ ω' :=
    flatBorelFamily_mem_kpEisensteinSections D₀ c hOpen hπ coefficient_pow σ hσ hf ν
  have hφgen := kpEisensteinSection_isGenuine D₀ σ c hOpen hπ coefficient_pow hσ
    (IsKPEisensteinCharacter.twist D₀ c hOpen hπ hσ hω ν) hφ
  have hψgen : ∀ z x, ψ (inl (D₀).cocycle z * x) = (ε z : ℂ) * ψ x := by
    intro z x
    simpa only [ψ, mul_assoc] using hφgen z (x * g)
  obtain ⟨hind, hrat⟩ := Submodule.mem_inf.mp hφ
  have hφrat := (mem_rationalTorusInvariantFunctions σ φ).mp hrat
  have hψrat (t : Fin r → Kˣ) (x : E) :
      ψ (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K t) * x) = ψ x := by
    simpa only [ψ, mul_assoc] using hφrat t (x * g)
  obtain ⟨-, -, hφlevel, htor, -⟩ := (mem_borelInducedFunctions p U _ _ ω' φ).mp hind
  have hψlevel : HasFiniteLevel p ψ := hφlevel.rightTranslation g
  obtain ⟨places, hplaces⟩ := (D₀).exists_finset_forall_mem_liftedLevelAway_mul_eq_of_hasFiniteLevel
    hψlevel
  let seed' := seed ∪ places.toLeft
  have hlevel (S : Finset (HeightOneSpectrum (𝓞 K))) (hS : seed' ⊆ S) (x y : E)
      (hy : y ∈ (D₀).liftedLevelAway (kpRootLevelPlaces S)) : ψ (x * y) = ψ x := by
    obtain ⟨z, hz, hz', hzy⟩ := (D₀).mem_liftedLevelAway_iff.mp hy
    apply hplaces y _ x
    refine (D₀).mem_liftedLevelAway_iff.mpr ⟨z, hz, fun v hv => hz' v ?_, hzy⟩
    rcases v with v | w
    · exact hS (Finset.mem_union_right seed (Finset.mem_toLeft.mpr hv))
    · trivial
  have hpowers (a : IdeleGroup K) (x : E) :
      ψ (kpAdelicCorootLift D₀ hne (e (a ^ n)) * x) =
        (normCharacter (e (a ^ n)) : ℂ) * ψ x := by
    let m := kpAdelicPowerCoroot D₀ c hne (e a)
    have ht := htor m (x * g)
    rw [show ω' m = 1 from
      kpEisensteinTwist_powerCoroot_eq_one_of_divisor hζ c hc ρ hJ s hs hcoeff hne hχ hdiv (e a),
      Units.val_one, one_mul, simplePowerCoroot_halfModulus hζ c hc ρ hJ s hs hne hij (e a)] at ht
    change φ (kpAdelicCorootLift D₀ hne ((e a) ^ n) * (x * g)) =
      (normCharacter ((e a) ^ n) : ℂ) * φ (x * g) at ht
    simpa only [ψ, mul_assoc, map_pow] using ht
  obtain ⟨S, hsub, htame, coef, hcoef, hsum⟩ :=
    kpSupportedCorootCoefficient hζ c hc ρ hJ s hs hcoeff hn σ hσ ε hεin
      ψ hψgen hψrat hne hpowers seed' (hlevel seed' (Finset.Subset.refl _))
  refine ⟨S, (Finset.subset_union_left (s₂ := places.toLeft)).trans hsub, htame, hne, coef,
    hlevel S hsub, hcoef, ?_⟩
  simpa only [ψ, one_mul] using hsum

end Langlands.KazhdanPatterson.WeilHilbertSymbol
