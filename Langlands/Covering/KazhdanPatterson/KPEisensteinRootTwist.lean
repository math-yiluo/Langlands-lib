import Langlands.Covering.GenuineBorelFlatFamilies
import Langlands.Covering.KazhdanPatterson.KPAdelicPowerCharacter
import Langlands.Covering.KazhdanPatterson.KPEisensteinTwist
import Langlands.Global.HeckeNormPower

/-!
# Unramified twists of adelic power coroot characters

The Borel height twist evaluates on a power coroot as a complex power of
the idelic norm, with exponent given by the corresponding root gap.
-/

noncomputable section

set_option autoImplicit false

universe u v

namespace Langlands.KazhdanPatterson

open Filter NumberField Langlands.Global Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (inl projection)
open scoped NNReal

attribute [local instance] trivialCoefficientAction

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (c : ℤ)

local notation "M" => kpPowerCenterPreimage D c
local notation "p" => kpNumberFieldAdelicProjection D
local notation "diag" => GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K)

private theorem coordinates_eq {m : M} {t : Fin r → Ideles K} (ht : diag t = p m) :
    kpPowerCenterCoordinates D c m = t := by
  have h := (kpPowerCenterCoordinates_spec D c m).trans ht.symm
  funext k
  apply Units.ext
  have hk := congrArg (fun g : AdelicGL K r => g.val k k) h
  simpa only [GroupScheme.GeneralLinear.diagonalMatrixUnits_val, Matrix.diagonal_apply_eq] using hk

private theorem height_on_powerCoroot (ν : Fin r → ℂ) {i j : Fin r} (hij : i ≠ j) (a : Ideles K) :
    borelHeightCharacter ν (kpPowerCenterCoordinates D c (kpAdelicPowerCoroot D c hij a)) =
      (HeckeCharacter.normPower K (n * (ν i - ν j)) (ideleClassMap K a) : ℂ) := by
  classical
  have hc := coordinates_eq D c (m := kpAdelicPowerCoroot D c hij a)
    (kpAdelicCorootLift_projects D hij (a ^ n)).symm
  rw [hc, borelHeightCharacter_eq_exp_sum, HeckeCharacter.normPower_apply,
    IdeleAbsoluteValue.ideleClass_class]
  let l : ℂ := (Real.log (((IdeleAbsoluteValue.full K a : ℝ≥0) : ℝ)) : ℂ)
  have hp : Complex.log (((IdeleAbsoluteValue.full K (a ^ n) : ℝ≥0) : ℝ) : ℂ) = n * l := by
    rw [← Complex.ofReal_log (IdeleAbsoluteValue.full_pos K (a ^ n)).le, map_pow,
      Units.val_pow_eq_pow_val, NNReal.coe_pow, Real.log_pow, Complex.ofReal_mul,
      Complex.ofReal_natCast]
  have hm : Complex.log (((IdeleAbsoluteValue.full K ((a ^ n)⁻¹) : ℝ≥0) : ℝ) : ℂ) = -(n * l) := by
    rw [← Complex.ofReal_log (IdeleAbsoluteValue.full_pos K ((a ^ n)⁻¹)).le, map_inv,
      Units.val_inv_eq_inv_val, NNReal.coe_inv, Real.log_inv, Complex.ofReal_neg,
      Complex.ofReal_log (IdeleAbsoluteValue.full_pos K (a ^ n)).le, hp]
  congr 1
  calc
    _ = ∑ k : Fin r, ((if k = i then n * l * ν i else 0) +
        (if k = j then -(n * l) * ν j else 0)) := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hi : k = i
      · subst k
        simp only [kpAdelicCorootCoordinates, eq_self, ite_true, ite_eq_right hij, hp, add_zero]
      by_cases hj : k = j
      · subst k
        simp only [kpAdelicCorootCoordinates, ite_eq_right hij.symm, eq_self, ite_true, hm, zero_add]
      simp [kpAdelicCorootCoordinates, hi, hj]
    _ = _ := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      change (n : ℂ) * l * ν i + -(n * l) * ν j = n * (ν i - ν j) * l
      ring

section Topology

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))

include hOpen hπ in
private theorem continuous_coordinates :
    let _ := D.adelicTopology
    Continuous (kpPowerCenterCoordinates D c) := by
  let _ := D.adelicTopology
  let _ := D.adelic_isTopologicalGroup hOpen
  apply continuous_pi
  intro k
  have he (m : M) : (kpPowerCenterCoordinates D c m k : Adeles K) = (p m).val k k := by
    have h := congrArg (fun g : AdelicGL K r => g.val k k) (kpPowerCenterCoordinates_spec D c m)
    simpa only [GroupScheme.GeneralLinear.diagonalMatrixUnits_val, Matrix.diagonal_apply_eq] using h
  have hv : Continuous (fun m : M => (kpPowerCenterCoordinates D c m k : Adeles K)) := by
    simp only [he]
    exact (Units.continuous_val.comp
      ((kpNumberFieldAdelicProjection_continuous D hOpen hπ).comp continuous_subtype_val)).matrix_elem k k
  apply Units.continuous_iff.mpr
  refine ⟨hv, ?_⟩
  have hinv := hv.comp (continuous_inv (G := M))
  change Continuous (fun m : M => (kpPowerCenterCoordinates D c m⁻¹ k : Adeles K)) at hinv
  simpa only [map_inv, Pi.inv_apply] using hinv

private theorem continuous_borelHeight (ν : Fin r → ℂ) :
    Continuous (borelHeightCharacter (K := K) ν) := by
  have he (t : Fin r → Ideles K) : borelHeightCharacter ν t =
      Complex.exp (∑ k, (Real.log (((IdeleAbsoluteValue.full K (t k) : ℝ≥0) : ℝ)) : ℂ) * ν k) := by
    rw [borelHeightCharacter_eq_exp_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [Complex.ofReal_log (IdeleAbsoluteValue.full_pos K (t k)).le]
  change Continuous (fun t : Fin r → Ideles K => borelHeightCharacter ν t)
  simp_rw [he]
  apply Complex.continuous_exp.comp
  apply continuous_finsetSum
  intro k _
  have hnorm : Continuous (fun t : Fin r → Ideles K =>
      ((IdeleAbsoluteValue.full K (t k) : ℝ≥0) : ℝ)) :=
    NNReal.continuous_coe.comp (Units.continuous_val.comp
      ((IdeleAbsoluteValue.full K).continuous.comp (continuous_apply k)))
  exact (Complex.continuous_ofReal.comp
    (hnorm.log fun t => (IdeleAbsoluteValue.full_pos K (t k)).ne')).mul continuous_const

include hOpen hπ in
/-- The unramified Borel twist of a continuous inducing character, as a continuous homomorphism. -/
def kpEisensteinContinuousTwist (ν : Fin r → ℂ) (ω : M →* ℂˣ)
    (hω : letI := D.adelicTopology; Continuous ω) :
    letI := D.adelicTopology
    M →ₜ* ℂˣ := by
  letI := D.adelicTopology
  have h : Continuous (fun m : M => (kpEisensteinTwist D c ν ω m : ℂ)) := by
    simp only [kpEisensteinTwist_apply]
    exact (Units.continuous_val.comp hω).mul
      ((continuous_borelHeight ν).comp (continuous_coordinates D c hOpen hπ))
  exact ⟨kpEisensteinTwist D c ν ω, Units.isEmbedding_val₀.continuous_iff.mpr h⟩

omit [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension] in
private theorem height_eq_one {m : M} {t : Fin r → Ideles K} (ht : diag t = p m)
    (h : ∀ k, IdeleAbsoluteValue.full K (t k) = 1) (ν : Fin r → ℂ) :
    borelHeightCharacter ν (kpPowerCenterCoordinates D c m) = 1 := by
  rw [coordinates_eq D c ht, borelHeightCharacter]
  simp [h]

/-- An unramified Borel twist preserves the continuity, genuineness and rational-torus
triviality of an inducing character. -/
theorem IsKPEisensteinCharacter.twist
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    {σ : RationalGL K r →* D.cocycle.Extension}
    (hσ : ∀ γ, p (σ γ) = AdelicGL.rational K r γ) {ε : A →* ℂˣ} {ω : M →* ℂˣ}
    (hω : IsKPEisensteinCharacter D c σ ε ω) (ν : Fin r → ℂ) :
    IsKPEisensteinCharacter D c σ ε (kpEisensteinTwist D c ν ω) := by
  let _ := D.adelicTopology
  refine ⟨(kpEisensteinContinuousTwist D c hOpen hπ ν ω hω.1).continuous, ?_, ?_⟩
  · intro a
    let m : M := ⟨inl D.cocycle a, inl_mem_kpPowerCenterPreimage D c a⟩
    have ht : diag 1 = p m := by
      rw [map_one]
      exact (kpNumberFieldAdelicProjection_inl D a).symm
    have h := height_eq_one D c ht (fun _ => map_one (IdeleAbsoluteValue.full K)) ν
    change kpEisensteinTwist D c ν ω m = ε a
    apply Units.ext
    rw [kpEisensteinTwist_apply, show ω m = ε a from hω.2.1 a, h, mul_one]
  · intro t m hm
    have ht : diag (fun k => diagonalUnits K (t k)) = p m := by
      rw [hm, hσ]
      apply Units.ext
      apply Matrix.ext
      intro k l
      rw [AdelicGL.rational_apply]
      simp only [GroupScheme.GeneralLinear.diagonalMatrixUnits_val]
      by_cases h : k = l
      · subst l
        simp only [Matrix.diagonal_apply_eq]
        rfl
      · simp only [Matrix.diagonal_apply_ne _ h, map_zero]
    have h := height_eq_one D c ht (fun k => IdeleAbsoluteValue.full_diagonalUnits K (t k)) ν
    apply Units.ext
    rw [kpEisensteinTwist_apply, hω.2.2 t m hm, h, mul_one]

end Topology

/-- On a power coroot, the Borel twist multiplies the inducing value by the idelic norm
to the power `n * (ν i - ν j)`. -/
theorem kpEisensteinTwist_powerCoroot (ν : Fin r → ℂ) (ω : M →* ℂˣ)
    {i j : Fin r} (hij : i ≠ j) (a : Ideles K) :
    kpEisensteinTwist D c ν ω (kpAdelicPowerCoroot D c hij a) =
      ω (kpAdelicPowerCoroot D c hij a) *
        HeckeCharacter.normPower K (n * (ν i - ν j)) (ideleClassMap K a) := by
  apply Units.ext
  rw [kpEisensteinTwist_apply, height_on_powerCoroot D c ν hij a, Units.val_mul]

namespace WeilHilbertSymbol

open KTheory

variable (hζ : (primitiveRoots n K).Nonempty)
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

/-- The Hecke character of the twisted inducing data is the norm twist of the original
power-coroot character. -/
theorem kpAdelicPowerHeckeCharacter_twist (ω : kpPowerCenterPreimage D₀ c →* ℂˣ)
    (hω : IsKPEisensteinCharacter D₀ c σ ε ω) (ν : Fin r → ℂ) {i j : Fin r} (hij : i ≠ j) :
    kpAdelicPowerHeckeCharacter hζ c hc ρ hJ s hs hcoeff hOpen hπ σ hσ ε
        (kpEisensteinTwist D₀ c ν ω) (hω.twist D₀ c hOpen hπ hσ ν) hij =
      kpAdelicPowerHeckeCharacter hζ c hc ρ hJ s hs hcoeff hOpen hπ σ hσ ε ω hω hij *
        HeckeCharacter.normPower K (n * (ν i - ν j)) := by
  apply ContinuousMonoidHom.ext
  intro a
  refine Quotient.inductionOn a ?_
  intro x
  change kpAdelicPowerHeckeCharacter hζ c hc ρ hJ s hs hcoeff hOpen hπ σ hσ ε
      (kpEisensteinTwist D₀ c ν ω) (hω.twist D₀ c hOpen hπ hσ ν) hij (ideleClassMap K x) =
    (kpAdelicPowerHeckeCharacter hζ c hc ρ hJ s hs hcoeff hOpen hπ σ hσ ε ω hω hij *
      HeckeCharacter.normPower K (n * (ν i - ν j))) (ideleClassMap K x)
  rw [ContinuousMonoidHom.mul_apply, kpAdelicPowerHeckeCharacter_class,
    kpAdelicPowerHeckeCharacter_class]
  exact kpEisensteinTwist_powerCoroot D₀ c ν ω hij x

end WeilHilbertSymbol

end Langlands.KazhdanPatterson
