import Langlands.Covering.KazhdanPatterson.KPTraceArchimedeanCentre
import Langlands.Covering.KazhdanPatterson.KPTraceCentralExtension
import Langlands.Covering.KazhdanPatterson.KPTraceAutomorphicCentreTopology

/-! # Existence of a unitary character on the adelic center -/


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
local notation "iR" => PositiveRealIdeles.full K
variable (σ : RationalGL K r →* (kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection (kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) (σ γ) =
    AdelicGL.rational K r γ)
local notation "C₀" => automorphicCentre hζ c hc ρ hJ s hs σ
local notation "Lh" => adelicScalarPowerHom hζ c hc ρ hJ s hs hcoeff
local notation "G" => Subgroup.center E
local notation "p∞" => kpCenterInfiniteProjection D₀

/-- The subgroup on which the central character is prescribed contains the
`n`-th powers of all central elements. -/
theorem pow_mem_adelicCoefficientScalarPower_range (z : G) : z ^ n ∈ (j).range := by
  obtain ⟨x, hx⟩ := exists_scalar_of_adelic_center D₀ z
  have he : P (z.val ^ n / L x) = 1 := by
    rw [map_div, map_pow, projection_adelicScalarPower, ← hx, map_pow, div_self']
  refine ⟨((z.val ^ n / L x).left, x), Subtype.ext ?_⟩
  change inl (D₀).cocycle (z.val ^ n / L x).left * L x = z.val ^ n
  rw [← (kpNumberFieldAdelicProjection_eq_one_iff D₀ _).mp he, div_mul_cancel]

private theorem project_infinite_power (x : (InfiniteAdeles K)ˣ) :
    p∞ (j (1, infiniteIdelesInclusion K x)) = scalar (x ^ n) := by
  change AdelicGL.infinite K r (P (inl (D₀).cocycle 1 * L (infiniteIdelesInclusion K x))) = _
  rw [map_one, one_mul, projection_adelicScalarPower, ← map_pow]
  change Matrix.GeneralLinearGroup.map (RingHom.fst (InfiniteAdeles K) (FiniteAdeles K))
    (Matrix.GeneralLinearGroup.scalar (Fin r) (infiniteIdelesInclusion K (x ^ n))) = _
  rw [Matrix.GeneralLinearGroup.map_scalar]
  rfl

variable [∀ v, TopologicalSpace ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension]
  [∀ v, IsTopologicalGroup ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).liftedLevel v :
    Set ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v)))
  [∀ v, T2Space ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension]

include hcoeff hσ hOpen hπ in
theorem exists_adelic_central_extension (hr : 0 < r)
    (ε : rootsOfUnity n K →* ℂˣ) (ω : Ideles K →* ℂˣ) (hω : Continuous ω)
    (hRat : ∀ b : Kˣ, ω (Global.diagonalUnits K b) = 1)
    (hPos : ∀ t : ℝ≥0ˣ, ω (iR t) = 1)
    (hLoc : ∀ (v : V) (b : (F v)ˣ), b ^ n = 1 → ω (kpPlaceIdeleInclusion v b) = 1) :
    letI := (D₀).adelicTopology
    ∃ η : G →* ℂˣ, Continuous η ∧ C₀ ≤ η.ker ∧ ∀ a, η (j a) = (ε.coprod ω) a := by
  let _ := (D₀).adelicTopology
  let _ := (D₀).adelic_isTopologicalGroup hOpen
  let _ : CommGroup (Subgroup.center E) :=
    { (inferInstance : Group (Subgroup.center E)) with
      mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.mp b.property a.val) }
  let _ : TopologicalSpace (rootsOfUnity n K) := ⊥
  let _ : DiscreteTopology (rootsOfUnity n K) := ⟨rfl⟩
  have hj := continuous_adelicCoefficientScalarPower hζ c hc ρ hJ s hs hcoeff hOpen hπ
  have hχ : Continuous (ε.coprod ω) :=
    ((show Continuous ε from continuous_of_discreteTopology).comp continuous_fst).mul
      (hω.comp continuous_snd)
  obtain ⟨B, hB, hrep⟩ := exists_compact_adelicCoefficientScalarPower_representatives
    hζ c hc ρ hJ s hs hcoeff σ hσ
  have hC := isClosed_automorphicCentre hζ c hc ρ hJ s hs hcoeff σ hσ hOpen hπ hr
  have hk := adelicCoefficientScalarPower_automorphic hζ c hc ρ hJ s hs hcoeff σ hσ hOpen hπ
    hr ε ω hω hRat hPos hLoc
  apply exists_continuous_character_of_compact_representatives j (ε.coprod ω) C₀ B hj hχ hC hB hk hrep
  apply exists_small_subgroup_of_local_lifts j hj p∞ (kpCenterInfiniteProjection_small D₀ hOpen hπ)
  intro U hU
  let f := fun a : (InfiniteAdeles K)ˣ => ((1 : rootsOfUnity n K), infiniteIdelesInclusion K a)
  have hf : Continuous f := continuous_const.prodMk (infiniteIdelesInclusion K).continuous
  have hf1 : f 1 = 1 := by simp [f]
  have hw : f ⁻¹' U ∈ 𝓝 (1 : (InfiniteAdeles K)ˣ) := (hf.tendsto 1) (by rwa [hf1])
  filter_upwards [kpCenterInfiniteProjection_local_lift D₀ hOpen hπ hr (NeZero.ne n) hw] with z hz
  obtain ⟨a, ha, he⟩ := hz
  exact ⟨f a, ha, (project_infinite_power hζ c hc ρ hJ s hs hcoeff a).trans he⟩

/-- The coefficient inclusion with codomain restricted to the adelic center. -/
def adelicCentralCoefficient : rootsOfUnity n K →* G :=
  (inl (D₀).cocycle).codRestrict _ ((D₀).cocycle.inl_mem_center)

include hcoeff hσ hOpen hπ in
/-- A unitary idelic character trivial on principal ideles, positive scalars and local
`n`-torsion extends along the corrected power map with any prescribed coefficient character. -/
theorem exists_unitary_adelic_central_character (hr : 0 < r)
    (ε : rootsOfUnity n K →* ℂˣ) (ω : Ideles K →* ℂˣ) (hω : Continuous ω)
    (hU : ∀ a, ‖(ω a : ℂ)‖ = 1)
    (hRat : ∀ b : Kˣ, ω (Global.diagonalUnits K b) = 1)
    (hPos : ∀ t : ℝ≥0ˣ, ω (iR t) = 1)
    (hLoc : ∀ (v : V) (b : (F v)ˣ), b ^ n = 1 → ω (kpPlaceIdeleInclusion v b) = 1) :
    letI := (D₀).adelicTopology
    ∃ η : G →* ℂˣ, Continuous η ∧ (∀ z, ‖(η z : ℂ)‖ = 1) ∧
      (∀ a, η (adelicCentralCoefficient hζ c hc ρ hJ s hs a) = ε a) ∧
      (∀ z : G, z.val ∈ kpAutomorphicSubgroup D₀ σ → η z = 1) ∧ ∀ x, η (Lh x) = ω x := by
  obtain ⟨η, hcη, hker, hη⟩ := exists_adelic_central_extension hζ c hc ρ hJ s hs hcoeff σ hσ
    hOpen hπ hr ε ω hω hRat hPos hLoc
  refine ⟨η, hcη, ?_, ?_, fun _ hz => MonoidHom.mem_ker.mp (hker hz), ?_⟩
  · intro z
    obtain ⟨⟨a, x⟩, he⟩ := pow_mem_adelicCoefficientScalarPower_range hζ c hc ρ hJ s hs hcoeff z
    have ha : a ^ n = 1 := Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)
    have heps : ‖(ε a : ℂ)‖ = 1 := by
      refine Complex.norm_eq_one_of_pow_eq_one ?_ (NeZero.ne n)
      rw [← Units.val_pow_eq_pow_val, ← map_pow, ha, map_one, Units.val_one]
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (NeZero.ne n)).mp
    rw [← norm_pow, ← Units.val_pow_eq_pow_val, ← map_pow, ← he, hη, one_pow]
    change ‖((ε a * ω x : ℂˣ) : ℂ)‖ = 1
    rw [Units.val_mul, norm_mul, heps, hU, one_mul]
  · intro a
    have he : adelicCentralCoefficient hζ c hc ρ hJ s hs a = j (a, 1) := by
      apply Subtype.ext
      change inl (D₀).cocycle a = inl (D₀).cocycle a * (Lh 1).val
      rw [map_one, Subgroup.coe_one, mul_one]
    rw [he, hη]
    change ε a * ω 1 = ε a
    rw [map_one, mul_one]
  · intro x
    have he : Lh x = j (1, x) := by
      apply Subtype.ext
      change L x = inl (D₀).cocycle 1 * L x
      rw [map_one, one_mul]
    rw [he, hη]
    change ε 1 * ω x = ω x
    rw [map_one, one_mul]

end WeilHilbertSymbol
end Langlands.KazhdanPatterson
