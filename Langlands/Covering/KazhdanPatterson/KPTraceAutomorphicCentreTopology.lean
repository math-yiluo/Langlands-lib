import Langlands.Covering.KazhdanPatterson.KPTraceAutomorphicKernel
import Langlands.Global.AdelicGLBorelBandCounting
import Langlands.Global.NormOneIdeleClassCompact
import Langlands.Global.AdelicBlockDeterminantCharacter

/-! # Closedness and compact representatives for the central character relations -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter Langlands.Global NumberField KTheory IsDedekindDomain
open GeneralLinear (scalar)
open NormalizedTwoCocycle.Extension (projection inl)
open scoped Classical NNReal _root_.Topology

attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
local notation "V" => KTheory.NumberFieldPlace K
local notation "F" => KTheory.placeCompletion K

open private isDiscrete_rational_range from Langlands.Global.AdelicGLBorelBandCounting
open Global.PrimitiveAdelicHeight Global.AdelicBlockDeterminantCharacter

private theorem isClosed_range_rational_lift {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] (p : G →* AdelicGL K r) (hp : Continuous p)
    (τ : RationalGL K r →* G) (hτ : ∀ γ, p (τ γ) = AdelicGL.rational K r γ) :
    IsClosed (τ.range : Set G) := by
  let f : τ.range → (AdelicGL.rational K r).range := fun y => ⟨p y, by
    obtain ⟨γ, hγ⟩ := y.property
    exact ⟨γ, (hτ γ).symm.trans (congrArg p hγ)⟩⟩
  have hf : Continuous f := (hp.comp continuous_subtype_val).subtype_mk _
  have hi : Function.Injective f := by
    rintro ⟨_, γ, rfl⟩ ⟨_, δ, rfl⟩ h
    have he : p (τ γ) = p (τ δ) := congrArg Subtype.val h
    rw [hτ, hτ] at he
    exact Subtype.ext (congrArg τ (AdelicGL.rational_injective K r he))
  let _ : DiscreteTopology (AdelicGL.rational K r).range :=
    isDiscrete_iff_discreteTopology.mp (isDiscrete_rational_range K r)
  let _ := DiscreteTopology.of_continuous_injective hf hi
  exact Subgroup.isClosed_of_discreteTopology

/-- The positive real parameter of an adelic matrix relative to the scalar `n`-th power
map. The determinant, base field degree and covering degree contribute to the exponent. -/
def positiveScalarParameter (K : Type) [Field K] [NumberField K] (r n : ℕ) :
    AdelicGL K r →ₜ* ℝ≥0ˣ :=
  (ContinuousMonoidHom.mk (Units.map (NNReal.rpowMonoidHom ((Module.finrank ℚ K * n * r : ℕ) : ℝ)⁻¹))
    (Continuous.units_map _ (NNReal.continuous_rpow_const (by positivity)))).comp (determinantNorm K r)

private theorem positiveScalarParameter_mul_rational (hr : 0 < r) (t : ℝ≥0ˣ) (γ : RationalGL K r) :
    positiveScalarParameter K r n (scalar (PositiveRealIdeles.full K t ^ n) * AdelicGL.rational K r γ) = t := by
  let m := Module.finrank ℚ K * n * r
  change Units.map (NNReal.rpowMonoidHom ((m : ℝ)⁻¹))
    (determinantNorm K r (AdelicGL.scalar K r (PositiveRealIdeles.full K t ^ n) *
      AdelicGL.rational K r γ)) = t
  rw [map_mul, determinantNorm_rational, mul_one, determinantNorm_scalar, map_pow (IdeleAbsoluteValue.full K),
    PositiveRealIdeles.absoluteValue_full, ← pow_mul, ← pow_mul, ← Nat.mul_assoc]
  exact Units.ext (NNReal.pow_rpow_inv_natCast t.val
    (show m ≠ 0 from mul_ne_zero (mul_ne_zero Module.finrank_pos.ne' (NeZero.ne n)) hr.ne'))

namespace WeilHilbertSymbol

variable (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K, (typeASteinbergProjection r (placeCompletion K v)).ker ≤
    Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K, (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K, Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ (v : KTheory.NumberFieldPlace K) (α : TypeARoot (r + 1)) (a b : (placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ v a b)⁻¹)

local notation "D₀" => kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
local notation "P" => kpNumberFieldAdelicProjection D₀
local notation "E" => NormalizedTwoCocycle.Extension (RestrictedProductCocycleData.cocycle D₀)
local notation "L" => adelicScalarPower hζ c hc ρ hJ s hs
local notation "j" => adelicCoefficientScalarPower hζ c hc ρ hJ s hs hcoeff
local notation "Z" => kpSplitCentreLift D₀
local notation "iR" => PositiveRealIdeles.full K
variable (σ : RationalGL K r →* (kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection (kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) (σ γ) =
    AdelicGL.rational K r γ)
local notation "C₀" => automorphicCentre hζ c hc ρ hJ s hs σ
local notation "Lh" => adelicScalarPowerHom hζ c hc ρ hJ s hs hcoeff

variable [TopologicalSpace (rootsOfUnity n K)] in

include hcoeff hσ in
theorem exists_compact_adelicCoefficientScalarPower_representatives :
    ∃ B : Set (rootsOfUnity n K × Ideles K), IsCompact B ∧ ∀ a, ∃ b ∈ B, j b / j a ∈ C₀ := by
  obtain ⟨B, hB, _, hrep⟩ := NormOneIdeleClass.exists_isCompact_fundamentalSet K
  refine ⟨Set.univ ×ˢ B, (Set.finite_univ.isCompact.prod hB), ?_⟩
  rintro ⟨ξ, x⟩
  let t := Units.map (NNReal.rpowMonoidHom ((Module.finrank ℚ K : ℝ)⁻¹)) (IdeleAbsoluteValue.full K x)
  have ht : t ^ Module.finrank ℚ K = IdeleAbsoluteValue.full K x :=
    Units.ext (NNReal.rpow_inv_natCast_pow _ Module.finrank_pos.ne')
  have hx : x / iR t ∈ NormOneIdeleClass.normOneIdeles K := by
    change IdeleAbsoluteValue.full K (x / iR t) = 1
    rw [map_div, PositiveRealIdeles.absoluteValue_full, ht]
    exact div_eq_one.mpr rfl
  obtain ⟨a, ha⟩ := hrep _ hx
  let y := Global.diagonalUnits K a / iR t
  have hy : j (1, y) ∈ C₀ := by
    have he : j (1, y) = Lh y := by
      apply Subtype.ext
      change inl (D₀).cocycle 1 * L y = L y
      rw [map_one, one_mul]
    rw [he]
    unfold y
    rw [map_div]
    exact (C₀).div_mem (adelicScalarPowerHom_principal_mem hζ c hc ρ hJ s hs hcoeff σ hσ a)
      (adelicScalarPowerHom_positiveReal_mem hζ c hc ρ hJ s hs hcoeff σ t)
  refine ⟨(1, y) * (ξ, x), ⟨Set.mem_univ _, ?_⟩, ?_⟩
  · change Global.diagonalUnits K a / iR t * x ∈ B
    rwa [div_mul_eq_mul_div, mul_div_assoc]
  · rw [map_mul, mul_div_cancel_right]
    exact hy

variable [∀ v, TopologicalSpace ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension]
  [∀ v, IsTopologicalGroup ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).liftedLevel v :
    Set ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v)))
  [∀ v, T2Space ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension]

include hcoeff hσ hOpen hπ in
theorem isClosed_automorphicCentre (hr : 0 < r) :
    letI := (D₀).adelicTopology
    IsClosed (C₀ : Set (Subgroup.center E)) := by
  let _ := (D₀).adelicTopology
  let _ := (D₀).adelic_t2Space hOpen hπ
  let _ := (D₀).adelic_isTopologicalGroup hOpen
  have hp := kpNumberFieldAdelicProjection_continuous D₀ hOpen hπ
  have hscl := isClosed_range_rational_lift P hp σ hσ
  let p := positiveScalarParameter K r n
  let f := fun z : Subgroup.center E => L (iR (p (P z.val)))
  have hf : Continuous f := continuous_subtype_val.comp
    ((continuous_adelicScalarPowerHom hζ c hc ρ hJ s hs hcoeff hOpen hπ).comp
      ((iR).continuous.comp (p.continuous.comp (hp.comp continuous_subtype_val))))
  have he : (C₀ : Set (Subgroup.center E)) =
      (fun z : Subgroup.center E => (f z)⁻¹ * z.val) ⁻¹' (σ.range : Set E) := by
    ext z
    constructor
    · intro hz
      obtain ⟨t, a, ha⟩ := exists_positiveReal_rational_of_mem_automorphic hζ c hc ρ hJ s hs
        hcoeff σ hσ hz
      have ht : p (P z.val) = t := by
        rw [← ha, map_mul, projection_adelicScalarPower, hσ]
        exact positiveScalarParameter_mul_rational hr _ _
      refine ⟨scalar a, ?_⟩
      change σ (scalar a) = (L (iR (p (P z.val))))⁻¹ * z.val
      rw [ht, ← ha, inv_mul_cancel_left]
    · rintro ⟨γ, hγ⟩
      have hfz : f z ∈ kpAutomorphicSubgroup D₀ σ :=
        adelicScalarPowerHom_positiveReal_mem hζ c hc ρ hJ s hs hcoeff σ _
      have hγ' : (f z)⁻¹ * z.val ∈ kpAutomorphicSubgroup D₀ σ :=
        Subgroup.mem_sup_right (show (f z)⁻¹ * z.val ∈ σ.range from ⟨γ, hγ⟩)
      have h := (kpAutomorphicSubgroup D₀ σ).mul_mem hfz hγ'
      rw [mul_inv_cancel_left] at h
      exact h
  rw [he]
  exact hscl.preimage (hf.inv.mul continuous_subtype_val)

variable [TopologicalSpace (rootsOfUnity n K)] [DiscreteTopology (rootsOfUnity n K)]

omit [∀ v, T2Space ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension] in
include hcoeff hOpen hπ in
theorem continuous_adelicCoefficientScalarPower :
    letI := (D₀).adelicTopology
    Continuous j := by
  let _ := (D₀).adelicTopology
  let _ := (D₀).adelic_isTopologicalGroup hOpen
  have hi : Continuous (inl (D₀).cocycle) := continuous_of_discreteTopology
  have hL : Continuous L := continuous_subtype_val.comp
    (continuous_adelicScalarPowerHom hζ c hc ρ hJ s hs hcoeff hOpen hπ)
  exact ((hi.comp continuous_fst).mul (hL.comp continuous_snd)).subtype_mk _

end WeilHilbertSymbol
end Langlands.KazhdanPatterson
