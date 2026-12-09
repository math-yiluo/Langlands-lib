import Langlands.Representation.RealReductive.UnitaryCartan.StableWeylIntegrationProof
import Langlands.Representation.RealReductive.UnitaryCartan.StableClassExistence
import Langlands.Representation.RealReductive.UnitaryCartan.MeasureTransport
import Mathlib.Topology.PartitionOfUnity

/-!
# Non-elliptic vanishing in characteristic polynomial coordinates

For `G = productUnitaryGroup ι n p`, a Haar measure `μG`, `c > 0` and a test function `f` whose
stable orbital integrals vanish at the regular non-elliptic points, the stable Weyl integration
formula near regular points shows that `∫_G f · (φ ∘ χ) dμG = 0` for every continuous `φ` of the
characteristic polynomial coefficients `χ` whose topological support meets `χ(G)` only in
coefficients of regular non-elliptic points (`hasNonEllipticCoeffVanishing`). The proof assumes
the existence of stable class measures at regular points
(`UnitaryRegularStableClassMeasuresStatement`).
-/

namespace Langlands.RealReductive

open MeasureTheory MeasureTheory.Measure Set
open scoped _root_.Topology

noncomputable section

attribute [local instance] productMatricesNormedRing productMatricesNormedAlgebra
  productMatrices_completeSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {p : ι → ℕ}

local notation "G" => productUnitaryGroup ι n p

variable (ι n p) in
/-- The vanishing of `∫_G f · (φ ∘ χ) dμG` for all continuous `φ` whose topological support
meets the characteristic polynomial coefficients `χ(G)` only at regular non-elliptic points. -/
def HasNonEllipticCoeffVanishing (μG : Measure G) (f : G → ℂ) : Prop :=
  ∀ φ : (ι → Fin n → ℂ) → ℂ, Continuous φ →
    (∀ g : G, charpolyCoeffs ι n p g ∈ tsupport φ →
      IsRegularPoint ι n p g ∧ ¬ IsEllipticPoint ι n p g) →
    ∫ g, f g * φ (charpolyCoeffs ι n p g) ∂μG = 0

omit [DecidableEq ι] in
/-- **Local vanishing.** Near the characteristic polynomial coefficients of a regular
non-elliptic point, the integrals `∫_G f · (ψ ∘ χ)` vanish for continuous `ψ` supported in
the coefficients of regular non-elliptic points. -/
theorem exists_nhds_integral_eq_zero
    (hexist : UnitaryRegularStableClassMeasuresStatement ι n p)
    {μG : Measure G} [IsHaarMeasure μG] {c : ℝ} (hc : 0 < c) {f : G → ℂ}
    (hf : IsTestFunction ι n p f) (hv : HasNonEllipticStableVanishing ι n p μG c f)
    {Z : Set (ι → Fin n → ℂ)}
    (hZ : ∀ g : G, charpolyCoeffs ι n p g ∈ Z → IsRegularPoint ι n p g ∧ ¬ IsEllipticPoint ι n p g)
    {γ : G} (hγ : IsRegularPoint ι n p γ) :
    ∃ N ∈ 𝓝 (charpolyCoeffs ι n p γ), ∀ ψ : (ι → Fin n → ℂ) → ℂ, Continuous ψ →
      (∀ z ∉ N, ψ z = 0) → (∀ z, ψ z ≠ 0 → z ∈ Z) →
      ∫ g, f g * ψ (charpolyCoeffs ι n p g) ∂μG = 0 := by
  classical
  obtain ⟨M₀⟩ := (hexist μG c hc γ hγ).some.nonempty_orbit
  obtain ⟨N, hN, U, -, -, hUreg, hform⟩ :=
    unitaryStableWeylIntegration (ι := ι) (n := n) (p := p) μG c hc γ hγ M₀
  refine ⟨N, hN, fun ψ hψ hψN hψZ => ?_⟩
  rw [hform ψ hψ hψN f hf fun u hu => (hexist μG c hc u (hUreg u hu)).some]
  refine (integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)).trans (integral_zero _ _)
  split_ifs with hu
  · by_cases h0 : ψ (charpolyCoeffs ι n p u) = 0
    · simp [h0]
    · obtain ⟨hreg, hell⟩ := hZ u (hψZ _ h0)
      rw [hv u hreg hell, mul_zero]
  · rfl

omit [DecidableEq ι] in
/-- **Non-elliptic vanishing in coefficient coordinates.** If the stable orbital integrals of the
test function `f` vanish at the regular non-elliptic points, then `∫_G f · (φ ∘ χ) dμG = 0` for
every continuous `φ` whose topological support meets `χ(G)` only at coefficients of regular
non-elliptic points. -/
theorem hasNonEllipticCoeffVanishing
    (hexist : UnitaryRegularStableClassMeasuresStatement ι n p)
    {μG : Measure G} [IsHaarMeasure μG] {c : ℝ} (hc : 0 < c) {f : G → ℂ}
    (hf : IsTestFunction ι n p f) (hv : HasNonEllipticStableVanishing ι n p μG c f) :
    HasNonEllipticCoeffVanishing ι n p μG f := by
  classical
  intro φ hφ hsupp
  set χ : G → (ι → Fin n → ℂ) := charpolyCoeffs ι n p with hχ
  have hχc : Continuous χ := continuous_charpolyCoeffs
  set K : Set G := tsupport f ∩ χ ⁻¹' tsupport φ with hK
  have hKc : IsCompact K := hf.1.isCompact.inter_right ((isClosed_tsupport φ).preimage hχc)
  have hZc : IsCompact (χ '' K) := hKc.image hχc
  -- local neighbourhoods
  have hloc : ∀ g ∈ K, ∃ N ∈ 𝓝 (χ g), ∀ ψ : (ι → Fin n → ℂ) → ℂ, Continuous ψ →
      (∀ z ∉ N, ψ z = 0) → (∀ z, ψ z ≠ 0 → z ∈ tsupport φ) →
      ∫ g, f g * ψ (χ g) ∂μG = 0 := fun g hg =>
    exists_nhds_integral_eq_zero hexist hc hf hv hsupp (hsupp g hg.2).1
  choose! N hN hNint using hloc
  -- a finite subcover
  have hcov : χ '' K ⊆ ⋃ g : K, interior (N g) := by
    rintro _ ⟨g, hg, rfl⟩
    exact mem_iUnion.2 ⟨⟨g, hg⟩, mem_interior_iff_mem_nhds.2 (hN g hg)⟩
  obtain ⟨t, ht⟩ := hZc.elim_finite_subcover (fun g : K => interior (N g))
    (fun _ => isOpen_interior) hcov
  -- a subordinate partition of unity
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate hZc.isClosed
    (fun i : t => interior (N i.1)) (fun _ => isOpen_interior) (by
      intro z hz
      obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (ht hz)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hzi⟩)
  have hsplit : ∀ g, f g * φ (χ g) = ∑ i : t, f g * (φ (χ g) * (ρ i (χ g) : ℂ)) := by
    intro g
    by_cases hfg : f g = 0
    · simp [hfg]
    by_cases hφg : φ (χ g) = 0
    · simp [hφg]
    have hgK : g ∈ K := ⟨subset_tsupport _ hfg, subset_tsupport _ hφg⟩
    have h1 : ∑ i : t, ρ i (χ g) = 1 := by
      have := ρ.sum_eq_one (mem_image_of_mem χ hgK)
      rwa [finsum_eq_sum_of_fintype] at this
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Complex.ofReal_sum, h1]
    simp
  have hint : ∀ i : t, Integrable (fun g => f g * (φ (χ g) * (ρ i (χ g) : ℂ))) μG := fun i =>
    (hf.continuous.mul ((hφ.comp hχc).mul
      (Complex.continuous_ofReal.comp ((ρ i).continuous.comp hχc)))).integrable_of_hasCompactSupport
      hf.1.mul_right
  rw [integral_congr_ae (Filter.Eventually.of_forall hsplit),
    integral_finsetSum _ (fun i _ => hint i)]
  refine Finset.sum_eq_zero fun i _ => ?_
  refine hNint i.1.1 i.1.2 (fun z => φ z * (ρ i z : ℂ))
    (hφ.mul (Complex.continuous_ofReal.comp (ρ i).continuous)) ?_ ?_
  · intro z hz
    have : ρ i z = 0 := by
      by_contra h
      exact hz (interior_subset (hρ i (subset_tsupport _ h)))
    simp [this]
  · intro z hz
    exact subset_tsupport _ (left_ne_zero_of_mul hz)

end

end Langlands.RealReductive
