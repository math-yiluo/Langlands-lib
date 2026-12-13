import Langlands.Covering.KazhdanPatterson.KPTraceIdeleKernel
import Langlands.Covering.KazhdanPatterson.KPAdelicDiscreteSpectrum
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! # The scalar power map modulo the automorphic subgroup -/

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

theorem ideleHilbertSelf_positiveReal (hζ : (primitiveRoots n K).Nonempty) (t : ℝ≥0ˣ) :
    ideleHilbertSelf hζ (PositiveRealIdeles.full K t) = 1 := by
  let u := Units.map (NNReal.rpowMonoidHom ((n : ℝ)⁻¹)) t
  have hu : u ^ n = t := Units.ext (NNReal.rpow_inv_natCast_pow t.val (NeZero.ne n))
  rw [← hu, map_pow, map_pow]
  exact Subtype.ext ((ideleHilbertSelf hζ (PositiveRealIdeles.full K u)).property)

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

/-- The corrected scalar power is the ordinary power of any lift above a positive scalar. -/
theorem adelicScalarPower_positiveReal {t : ℝ≥0ˣ} {x : E} (hx : P x = scalar (iR t)) :
    L (iR t) = x ^ n := by
  rw [adelicScalarPower_eq hζ c hc ρ hJ s hs hx, ideleHilbertSelf_positiveReal,
    map_one, one_pow, map_one, one_mul]

include hcoeff in
theorem kpSplitCentreLift_eq_range_adelicScalarPower :
    Z = ((Subgroup.center E).subtype.comp
      ((adelicScalarPowerHom hζ c hc ρ hJ s hs hcoeff).comp (iR).toMonoidHom)).range := by
  apply le_antisymm
  · rw [kpSplitCentreLift, Subgroup.closure_le]
    rintro y ⟨x, ⟨_, ⟨t, rfl⟩, ht⟩, rfl⟩
    exact ⟨t, adelicScalarPower_positiveReal hζ c hc ρ hJ s hs (t := t) (x := x) ht.symm⟩
  · rintro y ⟨t, rfl⟩
    obtain ⟨x, hx⟩ := kpNumberFieldAdelicProjection_surjective D₀ (scalar (iR t))
    exact Subgroup.subset_closure ⟨x, ⟨iR t, ⟨t, rfl⟩, hx.symm⟩,
      (adelicScalarPower_positiveReal hζ c hc ρ hJ s hs hx).symm⟩

variable (σ : RationalGL K r →* (kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection (kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) (σ γ) =
    AdelicGL.rational K r γ)

omit [NumberField K] in
private theorem central_sup_range {G : Type*} [Group G] {B : Subgroup G}
    (f : ℝ≥0ˣ →* Subgroup.center G) (hB : B = ((Subgroup.center G).subtype.comp f).range)
    (τ : GeneralLinear r K →* G) (hi : Function.Injective τ)
    {z : Subgroup.center G} (hz : z.val ∈ B ⊔ τ.range) :
    ∃ (t : ℝ≥0ˣ) (a : Kˣ), (f t).val * τ (scalar a) = z.val := by
  have hle : B ≤ Subgroup.center G := by
    rw [hB]
    rintro y ⟨t, rfl⟩
    exact (f t).property
  let _ := Subgroup.normal_of_le_center hle
  obtain ⟨y, hy, _, ⟨γ, rfl⟩, he⟩ := Subgroup.mem_sup_of_normal_left.mp hz
  have hγ : τ γ ∈ Subgroup.center G := by
    rw [eq_inv_mul_of_mul_eq he]
    exact (Subgroup.center G).mul_mem ((Subgroup.center G).inv_mem (hle hy)) z.property
  have hγ' : γ ∈ Subgroup.center (GeneralLinear r K) := by
    apply Subgroup.mem_center_iff.mpr
    intro g
    apply hi
    rw [map_mul, map_mul, Subgroup.mem_center_iff.mp hγ]
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hγ'
  obtain ⟨a, rfl⟩ := hγ'
  rw [hB] at hy
  obtain ⟨t, rfl⟩ := hy
  exact ⟨t, a, he⟩

/-- The part of the center on which every automorphic central character must be trivial. -/
def automorphicCentre : Subgroup (Subgroup.center E) :=
  (kpAutomorphicSubgroup D₀ σ).comap (Subgroup.center E).subtype

local notation "C₀" => automorphicCentre hζ c hc ρ hJ s hs σ

include hcoeff hσ in
/-- A central element of the automorphic subgroup is a product of a lifted positive
scalar and a rational scalar under the splitting. -/
theorem exists_positiveReal_rational_of_mem_automorphic {z : Subgroup.center E} (hz : z ∈ C₀) :
    ∃ (t : ℝ≥0ˣ) (a : Kˣ), L (iR t) * σ (scalar a) = z.val := by
  have hi : Function.Injective σ := by
    intro x y he
    apply AdelicGL.rational_injective K r
    exact (hσ x).symm.trans ((congrArg P he).trans (hσ y))
  exact central_sup_range (K := K) (r := r) (G := E) (B := Z) (z := z)
    ((adelicScalarPowerHom hζ c hc ρ hJ s hs hcoeff).comp (iR).toMonoidHom)
    (kpSplitCentreLift_eq_range_adelicScalarPower hζ c hc ρ hJ s hs hcoeff) σ hi hz

local notation "Lh" => adelicScalarPowerHom hζ c hc ρ hJ s hs hcoeff

include hcoeff in
theorem adelicScalarPowerHom_positiveReal_mem (t : ℝ≥0ˣ) : Lh (iR t) ∈ C₀ := by
  apply (show Z ≤ kpAutomorphicSubgroup D₀ σ from le_sup_left)
  rw [kpSplitCentreLift_eq_range_adelicScalarPower hζ c hc ρ hJ s hs hcoeff]
  exact ⟨t, rfl⟩

include hcoeff hσ in
theorem adelicScalarPowerHom_principal_mem (a : Kˣ) : Lh (Global.diagonalUnits K a) ∈ C₀ := by
  apply (show σ.range ≤ kpAutomorphicSubgroup D₀ σ from le_sup_right)
  exact ⟨scalar (a ^ n), (adelicScalarPower_principal hζ c hc ρ hJ s hs σ hσ a).symm⟩

variable [∀ v, TopologicalSpace ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension]
  [∀ v, IsTopologicalGroup ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).liftedLevel v :
    Set ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v)))
  [∀ v, T2Space ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension]

include hcoeff hσ hOpen hπ in
/-- The prescribed product of the coefficient and idelic characters kills the preimage
of the automorphic subgroup under the central power homomorphism. -/
theorem adelicCoefficientScalarPower_automorphic (hr : 0 < r)
    (ε : rootsOfUnity n K →* ℂˣ) (ω : Ideles K →* ℂˣ) (hω : Continuous ω)
    (hRat : ∀ b : Kˣ, ω (Global.diagonalUnits K b) = 1)
    (hPos : ∀ t : ℝ≥0ˣ, ω (iR t) = 1)
    (hLoc : ∀ (v : V) (b : (F v)ˣ), b ^ n = 1 → ω (kpPlaceIdeleInclusion v b) = 1) :
    (C₀).comap j ≤ (ε.coprod ω).ker := by
  intro p hp
  obtain ⟨t, a, he⟩ := exists_positiveReal_rational_of_mem_automorphic hζ c hc ρ hJ s hs hcoeff
    σ hσ (z := j p) hp
  let q : rootsOfUnity n K × Ideles K := (1, iR t)
  have hq : (j q).val = L (iR t) := by
    change inl (D₀).cocycle 1 * L (iR t) = _
    rw [map_one, one_mul]
  have hh : (j (q⁻¹ * p)).val = σ (scalar a) := by
    rw [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv, hq, ← he, inv_mul_cancel_left]
  obtain ⟨h₁, h₂⟩ := adelicCoefficientScalarPower_rational hζ c hc ρ hJ s hs hcoeff hOpen hπ
    hr σ hσ ω hω hRat hLoc hh
  have hχ : (ε.coprod ω) (q⁻¹ * p) = 1 := by
    change ε (q⁻¹ * p).1 * ω (q⁻¹ * p).2 = 1
    rw [h₁, h₂, map_one, one_mul]
  have hχq : (ε.coprod ω) q = 1 := by
    change ε 1 * ω (iR t) = 1
    rw [map_one, hPos, one_mul]
  rw [map_mul, map_inv, hχq, inv_one, one_mul] at hχ
  exact hχ

end WeilHilbertSymbol
end Langlands.KazhdanPatterson
