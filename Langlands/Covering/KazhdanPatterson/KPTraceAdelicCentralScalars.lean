import Langlands.Covering.KazhdanPatterson.KPTraceAdelicScalarPower
import Langlands.Covering.KazhdanPatterson.KPTraceCentralPowerDescent
import Langlands.Covering.KazhdanPatterson.KPAdelicBlockCommutationProof

/-! # Central lifts of scalars satisfying the power criterion -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open GeneralLinear (scalar)
open Langlands.Global NumberField KTheory Filter IsDedekindDomain JacquetLanglands BaseChange
open scoped Classical

attribute [local instance] trivialCoefficientAction

universe u

/-- The subgroup of scalars satisfying the power condition of the cover center. -/
def kpTraceCentralScalars (U : Type*) [CommGroup U] (n r : ℕ) (c : ℤ) : Subgroup U :=
  (powMonoidHom (α := U) n).range.comap (zpowGroupHom ((r : ℤ) - 1 + 2 * r * c))

theorem mem_kpTraceCentralScalars {U : Type*} [CommGroup U] {n r : ℕ} {c : ℤ} {a : U} :
    a ∈ kpTraceCentralScalars U n r c ↔ ∃ b : U, b ^ n = a ^ ((r : ℤ) - 1 + 2 * r * c) := Iff.rfl

theorem map_mem_kpTraceCentralScalars {U W : Type*} [CommGroup U] [CommGroup W]
    {n r : ℕ} {c : ℤ} {a : U} (f : U →* W) (ha : a ∈ kpTraceCentralScalars U n r c) :
    f a ∈ kpTraceCentralScalars W n r c := by
  obtain ⟨b, hb⟩ := mem_kpTraceCentralScalars.mp ha
  exact mem_kpTraceCentralScalars.mpr ⟨f b, by rw [← map_pow, hb, map_zpow]⟩

open private constant_mem_torusRadical_iff from Langlands.Covering.KazhdanPatterson.CoverCenter

theorem scalarLift_mem_center_of_power {F A : Type*} [Field F] [CommGroup A] {r n : ℕ}
    (σ : CentralTwoCocycle (GeneralLinear r F) A) (H : Fˣ →* Fˣ →* A) (c : ℤ)
    (hσ : ∀ t u : Fin r → Fˣ, σ (GeneralLinear.Iwasawa.diagonalUnits t,
      GeneralLinear.Iwasawa.diagonalUnits u) = torusPairing H c t u)
    (hr : 0 < r) (hskew : ∀ a b, H b a = (H a b)⁻¹) (hn : (n : F) ≠ 0)
    (hA : ∀ z : A, z ^ n = 1) (x : σ.Extension) {a : Fˣ} (hx : x.right = scalar a)
    (ha : a ∈ kpTraceCentralScalars Fˣ n r c) : x ∈ Subgroup.center σ.Extension := by
  rw [scalarLift_mem_center_iff σ H c hσ n hn hA x a hx, constant_mem_torusRadical_iff H c hr hskew]
  obtain ⟨b, hb⟩ := mem_kpTraceCentralScalars.mp ha
  intro d
  rw [← hb, map_pow, MonoidHom.pow_apply, hA]

open private placeEval map_kpNumberFieldAdelicProjection from
  Langlands.Covering.KazhdanPatterson.KPAdelicBlockCommutationProof

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}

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
local notation "Q" => kpNumberFieldLocalBruhatCocycle hζ c hc ρ
local notation "e" => kpNumberFieldLocalBruhatEquiv hζ c hc ρ hJ s hs

include hcoeff in
theorem localScalarLift_mem_center_of_power (hr : 0 < r) (v : V)
    (x : ((D₀).localCocycle v).Extension) {a : (F v)ˣ} (hx : x.right = scalar a)
    (ha : a ∈ kpTraceCentralScalars (F v)ˣ n r c) :
    x ∈ Subgroup.center ((D₀).localCocycle v).Extension := by
  have hn : (n : F v) ≠ 0 := by
    simpa only [map_natCast] using
      (map_ne_zero (algebraMap K (F v))).mpr (Nat.cast_ne_zero.mpr (NeZero.ne n))
  have hA (z : rootsOfUnity n K) : z ^ n = 1 :=
    Subtype.ext ((mem_rootsOfUnity n (z : Kˣ)).mp z.property)
  have hs' (a b : (F v)ˣ) : kpNumberFieldPlacePairing hζ v b a =
      (kpNumberFieldPlacePairing hζ v a b)⁻¹ := by
    exact congrArg Inv.inv (SteinbergSymbol.swap (placeSteinbergSymbol hζ v) a b)
  have hm := scalarLift_mem_center_of_power (Q v) (kpNumberFieldPlacePairing hζ v) c
    (kpNumberFieldLocalBruhatCocycle_diagonal hζ c hc ρ hcoeff v) hr hs' hn hA (e v x)
    ((kpNumberFieldLocalBruhatEquiv_right hζ c hc ρ hJ s hs v x).trans hx) ha
  apply Subgroup.mem_center_iff.mpr
  intro y
  apply (e v).injective
  rw [map_mul, map_mul, Subgroup.mem_center_iff.mp hm]

include hcoeff in
theorem adelicScalarLift_mem_center_of_power (hr : 0 < r) (x : E) {a : Ideles K}
    (hx : P x = scalar a) (ha : a ∈ kpTraceCentralScalars (Ideles K) n r c) :
    x ∈ Subgroup.center E := by
  apply Subgroup.mem_center_iff.mpr
  intro y
  obtain ⟨xl, rfl⟩ := (D₀).coverMap_surjective x
  obtain ⟨yl, rfl⟩ := (D₀).coverMap_surjective y
  rw [← map_mul, ← map_mul]
  apply congrArg (D₀).coverMap
  apply RestrictedProduct.ext
  intro v
  have hxv : (xl v).right = scalar (Units.map (placeEval v) a) := by
    rw [← (D₀).coverMap_right_apply, ← map_kpNumberFieldAdelicProjection D₀ _ v, hx,
      GeneralLinear.scalar, Matrix.GeneralLinearGroup.map_scalar]
  exact Subgroup.mem_center_iff.mp (localScalarLift_mem_center_of_power hζ c hc ρ hJ s hs hcoeff
    hr v (xl v) hxv (map_mem_kpTraceCentralScalars _ ha)) (yl v)

include hcoeff in
theorem rationalScalarLift_mem_center_of_power (hr : 0 < r) (σ : RationalGL K r →* E)
    (hσ : ∀ g, P (σ g) = AdelicGL.rational K r g) {a : Kˣ}
    (ha : a ∈ kpTraceCentralScalars Kˣ n r c) : σ (scalar a) ∈ Subgroup.center E := by
  apply adelicScalarLift_mem_center_of_power hζ c hc ρ hJ s hs hcoeff hr _ _
    (map_mem_kpTraceCentralScalars (Global.diagonalUnits K) ha)
  rw [hσ]
  change AdelicGL.rational K r (GroupScheme.GeneralLinear.diagonalMatrixUnits K (fun _ => a)) = _
  rw [rational_diagonalMatrixUnits]
  rfl

include hcoeff in
/-- Almost everywhere local scalar-power decompositions give a rational
factorization whose scalar maps into the full adelic center. -/
theorem exists_rational_central_mul_pow_of_eventually (hr : 0 < r) (σ : RationalGL K r →* E)
    (hσ : ∀ g, P (σ g) = AdelicGL.rational K r g) (g : GeneralLinear r K) (hg : IsRegularElliptic g)
    (h : ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite,
      ∃ (a : (v.adicCompletion K)ˣ) (x : GeneralLinear r (v.adicCompletion K)),
        a ∈ kpTraceCentralScalars (v.adicCompletion K)ˣ n r c ∧
          baseChange K (v.adicCompletion K) r g = scalar a * x ^ n) :
    ∃ (a : Kˣ) (x : GeneralLinear r K), σ (scalar a) ∈ Subgroup.center E ∧
      σ g = σ (scalar a) * σ x ^ n ∧ g = scalar a * x ^ n ∧ IsRegularElliptic (x ^ n) := by
  obtain ⟨b, x, hb, hx, he⟩ := exists_central_mul_pow_of_eventually c hζ g hg (by
    filter_upwards [h] with v hv
    obtain ⟨a, y, ha, hy⟩ := hv
    obtain ⟨u, hu⟩ := mem_kpTraceCentralScalars.mp ha
    exact ⟨a, u, y, hu, hy⟩)
  refine ⟨traceDeterminantScalar c g, x, rationalScalarLift_mem_center_of_power hζ c hc ρ hJ s hs
    hcoeff hr σ hσ (mem_kpTraceCentralScalars.mpr ⟨b, hb⟩), ?_, hx, he⟩
  rw [← map_pow, ← map_mul, ← hx]

end WeilHilbertSymbol
end Langlands.KazhdanPatterson
