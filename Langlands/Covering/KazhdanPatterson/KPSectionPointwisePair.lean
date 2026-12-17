import Langlands.Covering.KazhdanPatterson.KPSectionOrbitChart
import Langlands.Covering.KazhdanPatterson.KPSectionCalibration
import Langlands.Covering.KazhdanPatterson.KPLinearRootTraceCancellation

/-! # Detecting a regular power with pointwise matching tests -/
noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson
open BaseChange JacquetLanglands HarmonicAnalysis GeneralLinear KTheory
open GeneralLinear.Iwasawa (diagonalUnits)
open Hecke.TestFunction (characteristic characteristic_apply)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)
open scoped Classical
attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ} [Fintype (rootsOfUnity n F)]
  (hn : (n : F) ≠ 0) (κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
local notation "G" => GeneralLinear r F
local notation "σ" => κ.pointwiseMul (determinantTwist H c)
local notation "S" => kpTwistedStarMap hn κ H c

/-- A pointwise relation before the character sum is taken on the covering test. -/
structure KPSectionPointwisePair (f : G → ℂ) (u : (σ).Extension → ℂ) : Prop where
  scalar_invariant : ∀ a : Fˣ, a ^ n = 1 → ∀ y, f (scalar a * y) = f y
  pointwise : ∀ y : G, IsRegularSemisimple (y ^ n) →
    (kpWeylDiscriminantFactor (y ^ n) : ℂ) *
      (∑ a : rootsOfUnity n F, u (inl σ a * S y) * (ε.val a : ℂ)) =
        (kpWeylDiscriminantFactor y : ℂ) * f y

variable [CharZero F] [NeZero n]

private theorem pointwise_pullback (hζ : (primitiveRoots n F).Nonempty)
    (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
    (hd : ∀ a b : Fin r → Fˣ, (σ) (diagonalUnits a, diagonalUnits b) = torusPairing H c a b)
    (u : (σ).Extension → ℂ) (hu : ∀ z, u z ≠ 0 → IsRegularSemisimple (projection σ z)) :
    KPSectionPointwisePair hn κ H c ε (kpStarPullback hn κ H c ε u) u := by
  constructor
  · intro a ha y
    have hp : (scalar a * y) ^ n = y ^ n := by
      rw [(show Commute (scalar a) y from Matrix.GeneralLinearGroup.scalar_commute _ _).mul_pow,
        ← map_pow, ha, map_one, one_mul]
    by_cases hr : IsRegularSemisimple (y ^ n)
    · have hs : S (scalar a * y) = S y := kpStar_scalar_root hζ hn
        (fun b => Subtype.ext b.property) κ H c hH hd y hr ⟨a, ha⟩
      simp only [kpStarPullback, hp, hs, kpWeylDiscriminantFactor, weylDiscriminant_scalar_mul]
    · have hz (g : G) (hg : g ^ n = y ^ n) : kpStarPullback hn κ H c ε u g = 0 := by
        rw [kpStarPullback, Finset.sum_eq_zero, mul_zero, zero_div]
        intro b _
        apply mul_eq_zero_of_left
        by_contra h
        have h' := hu _ h
        rw [map_mul, projection_inl, one_mul, projection_kpTwistedStarMap, hg] at h'
        exact hr h'
      rw [hz _ hp, hz y rfl]
  · intro y hy
    rw [kpStarPullback, mul_div_cancel₀ _ (kpWeylFactor_regular (kpRegular_of_regular_pow hy)).1]

variable (D : LocalSplitData (projection (κ.pointwiseMul (determinantTwist H c))))

omit [CharZero F] [NeZero n] in
private theorem chart_detection {x : G} (hx : IsRegularSemisimple (x ^ n))
    {B : Set (σ).Extension} (h : KPSectionOrbitChart hn κ H c D x B) :
    letI := D.topology
    KPSectionDetectsAt x (kpStarPullback hn κ H c ε (characteristic h.clopen h.compact)) := by
  let := D.topology
  let u := characteristic h.clopen h.compact
  let f := kpStarPullback hn κ H c ε u
  let w := (kpWeylDiscriminantFactor (x ^ n) : ℂ) / (kpWeylDiscriminantFactor x : ℂ)
  have hw : w ≠ 0 := div_ne_zero (kpWeylFactor_regular hx).1
    (kpWeylFactor_regular (kpRegular_of_regular_pow hx)).1
  have he (g : G) : f (g⁻¹ * x * g) = if S (g⁻¹ * x * g) ∈ B then w else 0 := by
    have hp : (g⁻¹ * x * g) ^ n = g⁻¹ * x ^ n * g := by
      simpa only [inv_inv] using conj_pow (a := g⁻¹) (b := x) (i := n)
    unfold f kpStarPullback
    rw [hp, kpWeylDiscriminantFactor_conj, kpWeylDiscriminantFactor_conj,
      Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _)]
    · rw [map_one, one_mul, map_one, Units.val_one, mul_one]
      unfold u
      rw [characteristic_apply]
      split_ifs with hg
      · rw [Set.indicator_of_mem hg, mul_one]
      · rw [Set.indicator_of_notMem hg, mul_zero, zero_div]
    · intro a _ ha
      have ho : inl σ a * S (g⁻¹ * x * g) ∉ B := fun hb => ha (h.separates a g hb)
      unfold u
      rw [characteristic_apply, Set.indicator_of_notMem ho, zero_mul]
  have hxw : f x = w := by simpa only [inv_one, one_mul, mul_one, ite_eq_left h.contains] using he 1
  change KPSectionDetectsAt x f
  refine kpSectionDetectsAt_of_constant (hxw ▸ hw) ?_
  intro g hg
  rw [he, hxw]
  split
  · rfl
  · exact False.elim (hg ((he g).trans (ite_eq_right (by assumption))))

/-- Arbitrarily small unaveraged covering support is possible at a regular power. -/
theorem exists_kpSectionPointwisePair (hζ : (primitiveRoots n F).Nonempty)
    (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
    (hd : ∀ a b : Fin r → Fˣ, (σ) (diagonalUnits a, diagonalUnits b) = torusPairing H c a b)
    {x : G} (hx : IsRegularSemisimple (x ^ n)) :
    letI := D.topology
    ∀ V ∈ nhds (S x), ∃ (f : SchwartzBruhat G) (u : SchwartzBruhat (σ).Extension),
      KPSectionPointwisePair hn κ H c ε f u ∧ KPSectionDetectsAt x f ∧
      ∀ y, u y ≠ 0 → y ∈ V ∧ IsRegularSemisimple (projection σ y) := by
  let := D.topology
  intro V hV
  obtain ⟨B, hB, h⟩ := exists_kpSectionOrbitChart hn κ H c D hx hV
  let u := characteristic h.clopen h.compact
  have hs (z) (hz : u z ≠ 0) : z ∈ B := by
    by_contra he
    exact hz (Set.indicator_of_notMem he _)
  have hr (z) (hz : u z ≠ 0) := h.regular z (hs z hz)
  refine ⟨⟨_, kpStarPullback_mem hn κ H c D ε u hr (kpRegularStarContinuity hn κ H c D)⟩,
    u, pointwise_pullback hn κ H c ε hζ hH hd u hr, chart_detection hn κ H c ε D hx h, ?_⟩
  exact fun z hz => ⟨hB (hs z hz), hr z hz⟩

end Langlands.KazhdanPatterson
