import Langlands.Covering.KazhdanPatterson.KPNormalizedFlatSmoothness
import Langlands.Covering.KazhdanPatterson.KPNormalizedFlatTranslation
import Langlands.Covering.KazhdanPatterson.KPPlaceHeightFactorization

/-! # Compact translation of untwisted normalized flat values -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open NumberField Filter Set _root_.MeasureTheory
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.Global.PrimitiveAdelicHeight
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u v

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type v} [CommGroup A] [Finite A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A} {c : ℤ}
  [∀ q, TopologicalSpace (D.localCocycle q).Extension]
  [∀ q, IsTopologicalGroup (D.localCocycle q).Extension]
  {hOpen : ∀ᶠ q in cofinite, IsOpen (D.liftedLevel q : Set (D.localCocycle q).Extension)}
  {hπ : ∀ q, IsLocalHomeomorph (projection (D.localCocycle q))}
  {hA : ∀ a : A, a ^ n = 1} {σ : RationalGL K r →* D.cocycle.Extension}
  {hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ}
  {ω : kpPowerCenterPreimage D c →* ℂˣ} {ε : A →* ℂˣ} {l : Fin r → ℝ}
  {μ : @Measure (Adeles K) (borel (Adeles K))}
  {N : Equiv.Perm (Fin r) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ}
  {χ : Fin r → Fin r → HeckeCharacter K} {Λ : Fin r → Fin r → ℂ → ℂ}

local notation "E" => D.cocycle.Extension
local notation "P" => kpNumberFieldAdelicProjection D
local notation "Γ" => kpEisensteinSections D c σ hOpen hπ hA hσ
local notation "V" => (Fin r → ℂ)
local notation "W" => Equiv.Perm (Fin r)
local notation "nt" => kpNormalizedFlatSection D N

private abbrev sourceStrip (n : ℕ) (l : Fin r → ℝ) : Set V :=
  {z | ∀ i j : Fin r, i < j → (n : ℝ) * ((l j + (z j).re) - (l i + (z i).re)) < 1}

omit [Finite A] [∀ q, TopologicalSpace (D.localCocycle q).Extension]
  [∀ q, IsTopologicalGroup (D.localCocycle q).Extension] in
private theorem height_mul_compact {k : E} (hk : P k ∈ standardCompact K r) (z : V) (x : E) :
    borelIwasawaHeightCharacter z (P (x * k)) = borelIwasawaHeightCharacter z (P x) := by
  simp only [map_mul, borelIwasawaHeightCharacter, iwasawaNorm_mul_of_mem_standardCompact hk]

variable (hN : IsKPNormalizedIntertwiningFamily D c hOpen hπ hA σ hσ ε μ N)
  (hμ : IsCovolumeOneAdeleHaar μ)
  (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
  (hχ : ∀ i j, i ≠ j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j))
  (hχinv : ∀ i j, i ≠ j → χ j i = (χ i j)⁻¹)
  (hΛ : ∀ i j, i ≠ j → (χ i j).IsCompletedLFunction (Λ i j))

include hN hμ hω hl hχ hχinv hΛ in
/-- The untwisted flat value commutes with right translation by any lift of a
standard compact element. -/
theorem IsKPNormalizedIntertwiningFamily.kpNormalizedFlatSection_rightCompactTranslation
    {f : E → ℂ} (hf : f ∈ Γ ω) (w : W) {z : V} (hz : z ∈ sourceStrip n l)
    {k : E} (hk : P k ∈ standardCompact K r) :
    nt w (flatBorelFamily P (fun x => f (x * k))) z =
      fun x => nt w (flatBorelFamily P f) z (x * k) := by
  have hflat : flatBorelFamily P (fun x => f (x * k)) z =
      fun x => flatBorelFamily P f z (x * k) := by
    funext x
    simp only [flatBorelFamily_eq_borelIwasawaHeightCharacter, height_mul_compact hk]
  have hop : N w (fun x => flatBorelFamily P f z (x * k)) =
      fun x => N w (flatBorelFamily P f z) (x * k) :=
    funext fun x => hN.flatValue_rightTranslation hμ hω hl hχ hχinv hΛ hf w x k hz
  funext x
  simp only [kpNormalizedFlatSection]
  rw [hflat, hop]
  simp only [flatBorelFamily_eq_borelIwasawaHeightCharacter, height_mul_compact hk]

include hN hμ hω hl hχ hχinv hΛ in
/-- An untwisted normalized flat value preserves a right period above the standard compact. -/
theorem IsKPNormalizedIntertwiningFamily.kpNormalizedFlatSection_rightInvariant
    {f : E → ℂ} (hf : f ∈ Γ ω) (w : W) {z : V} (hz : z ∈ sourceStrip n l)
    {k : E} (hk : P k ∈ standardCompact K r) (hfk : ∀ x, f (x * k) = f x) (x : E) :
    nt w (flatBorelFamily P f) z (x * k) = nt w (flatBorelFamily P f) z x := by
  have h := hN.kpNormalizedFlatSection_rightCompactTranslation hμ hω hl hχ hχinv hΛ hf w hz hk
  rw [funext hfk] at h
  exact (congrFun h x).symm

include hN hμ hω hl hχ hχinv hΛ in
set_option maxHeartbeats 650000 in
/-- An untwisted normalized flat value of an infinite compact-finite section is
itself infinite compact-finite. -/
theorem IsKPNormalizedIntertwiningFamily.kpNormalizedFlatSection_isInfiniteCompactFinite
    {f : E → ℂ} (hf : f ∈ Γ ω) (hfin : IsInfiniteCompactFinite P f)
    (w : W) {z : V} (hz : z ∈ sourceStrip n l) :
    IsInfiniteCompactFinite P (nt w (flatBorelFamily P f) z) := by
  let B := infiniteCompactPreimage P
  let ρ := (Whittaker.rightTranslation ℂ E).comp B.subtype
  let R := FiniteVectors.orbitSpan ρ f
  let : FiniteDimensional ℂ R := hfin
  have hR : R ≤ Γ ω := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact kpEisensteinSections_comp_mul_right D c hOpen hπ hA σ hσ hf k
  let R₀ := R.comap (Γ ω).subtype
  let : FiniteDimensional ℂ R₀ :=
    LinearEquiv.finiteDimensional (Submodule.comapSubtypeEquivOfLe hR).symm
  let M : Γ ω →ₗ[ℂ] E → ℂ := LinearMap.pi fun x =>
    borelIwasawaHeightCharacter (-kpWeylParameter w z) (P x) •
      hN.flatValueEval hμ hω hl hχ hχinv hΛ w x z
  have hM (g : Γ ω) : M g = nt w (flatBorelFamily P g.val) z := by
    funext x
    simp only [M, LinearMap.pi_apply, LinearMap.smul_apply, smul_eq_mul, kpNormalizedFlatSection,
      flatBorelFamily_eq_borelIwasawaHeightCharacter, hN.flatValueEval_apply hμ hω hl hχ hχinv hΛ w x hz]
  change FiniteDimensional ℂ (FiniteVectors.orbitSpan ρ (nt w (flatBorelFamily P f) z))
  apply Submodule.finiteDimensional_of_le (S₂ := R₀.map M)
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  have hk : P k ∈ standardCompact K r := by
    obtain ⟨t, ht, he⟩ := k.property
    change (AdelicGL.ofInfinite K r) t = P k at he
    rw [← he]
    exact (mem_standardCompact_iff K r _).mpr
      ⟨by rwa [AdelicGL.infinite_ofInfinite],
        by rw [AdelicGL.ofInfinite_eq_pair, AdelicGL.finite_pair]; exact one_mem _⟩
  have hmem := FiniteVectors.action_mem_orbitSpan ρ k f
  refine ⟨⟨ρ k f, hR hmem⟩, hmem, ?_⟩
  rw [hM]
  exact hN.kpNormalizedFlatSection_rightCompactTranslation hμ hω hl hχ hχinv hΛ hf w hz hk

omit [Finite A] [∀ q, TopologicalSpace (D.localCocycle q).Extension]
  [∀ q, IsTopologicalGroup (D.localCocycle q).Extension] in
/-- Every element of the product of the lifted levels away from a set projects
to the standard compact. -/
theorem kpNumberFieldAdelicProjection_mem_standardCompact_of_mem_liftedLevelAway
    {S : Set (KTheory.NumberFieldPlace K)} {k : E} (hk : k ∈ D.liftedLevelAway S) :
    P k ∈ standardCompact K r := by
  obtain ⟨x, hx, -, rfl⟩ := D.mem_liftedLevelAway_iff.mp hk
  exact kpNumberFieldAdelicProjection_coverMap_mem_standardCompact D x hx

/-- The normalized flat map on the strip preserves infinite compact-finiteness
and right invariance under any subgroup of lifted levels away from a set of places. -/
def KPNormalizedFlatCompactTranslationStatement : Prop :=
  have := ‹Finite A›;
  IsCovolumeOneAdeleHaar μ →
  IsKPNormalizedIntertwiningFamily D c hOpen hπ hA σ hσ ε μ N →
  IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
  (∀ i j, i ≠ j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j)) →
  (∀ i j, i ≠ j → χ j i = (χ i j)⁻¹) →
  (∀ i j, i ≠ j → (χ i j).IsCompletedLFunction (Λ i j)) →
  ∀ (f : E → ℂ), f ∈ Γ ω → ∀ (w : W) (z : V), z ∈ sourceStrip n l →
    (IsInfiniteCompactFinite P f → IsInfiniteCompactFinite P (nt w (flatBorelFamily P f) z)) ∧
    ∀ (S : Set (KTheory.NumberFieldPlace K)) (k : E), k ∈ D.liftedLevelAway S →
      (∀ x, f (x * k) = f x) → ∀ x,
        nt w (flatBorelFamily P f) z (x * k) = nt w (flatBorelFamily P f) z x

theorem kpNormalizedFlatCompactTranslation :
    KPNormalizedFlatCompactTranslationStatement (hOpen := hOpen) (hπ := hπ) (hA := hA)
      (hσ := hσ) (ε := ε) (ω := ω) (μ := μ) (N := N) (l := l) (χ := χ) (Λ := Λ) := by
  intro hμ hN hω hl hχ hχinv hΛ f hf w z hz
  refine ⟨fun hfin =>
    hN.kpNormalizedFlatSection_isInfiniteCompactFinite hμ hω hl hχ hχinv hΛ hf hfin w hz, ?_⟩
  intro S k hk hfk
  exact hN.kpNormalizedFlatSection_rightInvariant hμ hω hl hχ hχinv hΛ hf w hz
    (kpNumberFieldAdelicProjection_mem_standardCompact_of_mem_liftedLevelAway hk) hfk

end Langlands.KazhdanPatterson
