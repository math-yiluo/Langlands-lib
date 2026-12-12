import Langlands.Representation.RealReductive.CartanWeylPairingLocalization
import Langlands.Representation.RealReductive.SphericalXiWeightMajorants

/-! # Character-weight integrability from a finite Cartan cover -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.LinearLieGroup Langlands.QuotientIntegration MeasureTheory MeasureTheory.Measure

open private conjSubalgebra_mul from Langlands.Representation.RealReductive.CartanFrameCompact
open private norm_sphericalXiWeight from
  Langlands.Representation.RealReductive.CartanCharacterWeightIntegrability
open private exists_cartanCompatibleMeasure from
  Langlands.Representation.RealReductive.CartanWeylPairingLocalization

universe u v w

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}

/-- A family of θ-stable Cartans whose regular conjugates cover the regular set of `⁰G`. -/
def IsThetaStableCartanCover (R : RealReductiveGroup A G) {ι : Type*}
    (b : ι → LieSubalgebra ℝ R.lieAlgebra) : Prop :=
  (∀ i, R.IsThetaStableCartan (b i)) ∧
    (⋃ i, R.cartanRegularConjugates (b i)) = {g : R.zeroGroup | R.IsRegular (g : G)}

/-- For connected real points, finitely many θ-stable Cartans cover the regular set. -/
theorem exists_fin_thetaStableCartanCover (hR : R.IsConnectedRealPoints) :
    ∃ (n : ℕ) (b : Fin n → LieSubalgebra ℝ R.lieAlgebra), R.IsThetaStableCartanCover b := by
  classical
  let hI := connectedRealPointsInnerType A G R hR
  obtain ⟨S, hS, hRep⟩ := R.exists_finset_cartanSubalgebra_conj hI
  choose a ha using fun i : S => R.exists_thetaStableCartan_conj hI (hS i.1 i.2)
  let e := Fintype.equivFin (↥S)
  let b (i : Fin (Fintype.card (↥S))) :=
    R.conjSubalgebra (a (e.symm i) : G) (e.symm i : LieSubalgebra ℝ R.lieAlgebra)
  refine ⟨_, b, fun i => ha (e.symm i), R.iUnion_cartanRegularConjugates hR b ?_⟩
  intro 𝔨 h𝔨
  obtain ⟨j, hj, g, hg⟩ := hRep 𝔨 h𝔨
  let i : S := ⟨j, hj⟩
  refine ⟨e i, a i * g, ?_⟩
  rw [← R.cartanSubgroup_conjSubalgebra, Subgroup.coe_mul, conjSubalgebra_mul R, hg]
  simp only [b, Equiv.symm_apply_apply]
  rfl

/-- Integrability on the strata of a finite θ-stable Cartan cover gives integrability on `⁰G`. -/
theorem integrable_of_thetaStableCartanCover (hR : R.IsConnectedRealPoints)
    {ι : Type*} [Finite ι] {b : ι → LieSubalgebra ℝ R.lieAlgebra}
    (hb : R.IsThetaStableCartanCover b)
    {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {F : R.zeroGroup → ℂ}
    (hF : ∀ i, IntegrableOn F (R.cartanRegularConjugates (b i)) μ) :
    Integrable F μ := by
  have hInt : IntegrableOn F (⋃ i, R.cartanRegularConjugates (b i)) μ :=
    integrableOn_finite_iUnion.mpr hF
  rw [hb.2] at hInt
  have hFull : μ.restrict {g : R.zeroGroup | R.IsRegular (g : G)} = μ :=
    Measure.restrict_eq_self_of_ae_mem (R.ae_isRegular_zeroGroup hR μ)
  rwa [IntegrableOn, hFull] at hInt
/-- Polynomial character growth and uniform normalized orbital bounds for spherical
weights give integrability against one spherical weight on `⁰G`. The orbital weight
exponent may depend on the Cartan. -/
theorem exists_integrable_mul_sphericalXiWeight_of_cartanEstimates_with_local_weight
    (hR : R.IsConnectedRealPoints) (d : R.IwasawaCoordinates)
    {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {π : HilbertRepresentation.{v, w} G}
    {χ : R.splitComponent →* ℂˣ} (hχ : Continuous χ)
    {Θ : R.zeroGroup → ℂ} (hΘ : IsRegularCharacterFunction π χ μ Θ)
    {growth : ℝ} (hGrowthNonneg : 0 ≤ growth)
    (hLength : ∀ 𝔥 : LieSubalgebra ℝ R.lieAlgebra, R.IsThetaStableCartan 𝔥 →
      ∃ L : ℝ, 0 < L ∧ ∀ (s : R.cartanSubgroup 𝔥) (x : R.zeroGroup), R.IsRegular (s : G) →
        1 + R.cartanLength (s : G) ≤ L * (1 + R.cartanLength (↑(x⁻¹ * (s : R.zeroGroup) * x) : G)))
    (hOrbital : ∀ 𝔥 : LieSubalgebra ℝ R.lieAlgebra, R.IsThetaStableCartan 𝔥 →
      ∃ r₀ : ℝ, 0 ≤ r₀ ∧
      ∃ (μH : Measure (R.cartanSubgroup 𝔥)) (_ : μH.IsHaarMeasure) (_ : IsMulRightInvariant μH)
        (ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥))) (K : ℝ),
      IsCompatible (R.cartanSubgroup 𝔥) μ μH ν ∧
      ∀ s : R.cartanSubgroup 𝔥, R.IsRegular (s : G) →
        Integrable (centralizingOrbitFunction (R.cartanSubgroup 𝔥) (s : R.zeroGroup)
          (sphericalXiWeight d r₀)) ν ∧
        R.normalizedAbsoluteCartanOrbitalIntegral 𝔥 ν (sphericalXiWeight d r₀) s ≤ K)
    (hGrowth : ∀ 𝔥 : LieSubalgebra ℝ R.lieAlgebra, R.IsThetaStableCartan 𝔥 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ s : R.cartanSubgroup 𝔥, R.IsRegular (s : G) →
        Real.sqrt |R.weylDiscriminant (s : G)| * ‖Θ (s : R.zeroGroup)‖ ≤
          C * (1 + R.cartanLength (s : G)) ^ growth) :
    ∃ r : ℝ, 0 ≤ r ∧ Integrable (fun g => Θ g * sphericalXiWeight d r g) μ := by
  classical
  obtain ⟨n, b, hb⟩ := exists_fin_thetaStableCartanCover hR
  choose r₀ hr₀ hOrb using fun i : Fin n => hOrbital (b i) (hb.1 i)
  let rBase := ∑ i : Fin n, r₀ i
  have hrBase : 0 ≤ rBase := Finset.sum_nonneg fun i _ => hr₀ i
  let decay : ℝ := growth + Module.finrank ℝ R.lieAlgebra + 1
  have hDecay : 0 ≤ decay := by
    dsimp [decay]
    positivity
  let r := rBase + decay
  let f := sphericalXiWeight d r
  have hf : Continuous f := continuous_sphericalXiWeight d r
  have hMeas : AEStronglyMeasurable Θ μ := by
    have hFull : μ.restrict {g : R.zeroGroup | R.IsRegular (g : G)} = μ :=
      Measure.restrict_eq_self_of_ae_mem (R.ae_isRegular_zeroGroup hR μ)
    rw [← hFull]
    exact hΘ.1.aestronglyMeasurable R.isOpen_regularZeroGroup.measurableSet
  have hInt : Integrable (fun g => f g * Θ g) μ := by
    refine integrable_of_thetaStableCartanCover hR hb fun i => ?_
    let 𝔥 := b i
    have h𝔥 := hb.1 i
    obtain ⟨μH, hμH, hRight, ν, K, hComp, hK⟩ := hOrb i
    obtain ⟨L, hL, hLen⟩ := hLength 𝔥 h𝔥
    obtain ⟨C, hC, hCGrowth⟩ := hGrowth 𝔥 h𝔥
    let t := r - r₀ i
    have hBase : r₀ i ≤ rBase :=
      Finset.single_le_sum (fun j _ => hr₀ j) (Finset.mem_univ i)
    have ht : decay ≤ t := by
      dsimp [t, r]
      linarith
    have hDom (g : R.zeroGroup) :
        ‖f g‖ ≤ 1 * (1 + R.cartanLength (g : G)) ^ (-t) * ‖sphericalXiWeight d (r₀ i) g‖ := by
      let a := 1 + R.cartanLength (g : G)
      have ha : 0 < a := by
        dsimp [a]
        linarith [R.cartanLength_nonneg (g : G)]
      apply le_of_eq
      simp only [f, norm_sphericalXiWeight, one_mul]
      change sphericalXi d (g : G) * a ^ (-r) =
        a ^ (-t) * (sphericalXi d (g : G) * a ^ (-r₀ i))
      rw [show -r = -t + -r₀ i by dsimp [t]; ring, Real.rpow_add ha]
      ring
    have hGap : (Module.finrank ℝ (R.cartanSplitSubspace 𝔥) : ℝ) < t - growth := by
      have hDim : (Module.finrank ℝ (R.cartanSplitSubspace 𝔥) : ℝ) ≤
          Module.finrank ℝ R.lieAlgebra := by
        exact_mod_cast Submodule.finrank_le (R.cartanSplitSubspace 𝔥)
      dsimp [decay] at ht
      linarith
    have hBound := orbitalDecay_of_normalizedAbsoluteCartanOrbitalIntegral_le hR h𝔥.1 ν
      hf (by norm_num : (0 : ℝ) ≤ 1) hL (hDecay.trans ht) hLen hDom hK
    exact integrableOn_mul_of_cartanOrbitalDecay hR h𝔥 μ μH ν hComp
      (hf.aestronglyMeasurable.mul hMeas)
      (fun x {g} hg => R.regularCharacterFunction_innerConj_eq
        (connectedRealPointsInnerType A G R hR) x hχ hΘ g hg)
      (fun s hs => (hBound s hs).1) hC hGap hCGrowth (fun s hs => (hBound s hs).2)
  exact ⟨r, add_nonneg hrBase hDecay, by simpa only [f, mul_comm (sphericalXiWeight d r _)] using hInt⟩

/-- The order-zero rank-one orbital estimate and polynomial growth of the normalized
regular character give integrability against a spherical weight. -/
theorem exists_integrable_mul_sphericalXiWeight_of_rankOneOrbitalEstimate
    (hReg : InvariantIntegralRegularityRankOneStatement.{u, v})
    (hR : R.IsConnectedRealPoints) (hRank : R.HasSplitRankAtMostOne) (d : R.IwasawaCoordinates)
    {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {π : HilbertRepresentation.{v, w} G}
    {χ : R.splitComponent →* ℂˣ} (hχ : Continuous χ)
    {Θ : R.zeroGroup → ℂ} (hΘ : IsRegularCharacterFunction π χ μ Θ)
    {growth : ℝ} (hGrowthNonneg : 0 ≤ growth)
    (hGrowth : ∀ 𝔥 : LieSubalgebra ℝ R.lieAlgebra, R.IsThetaStableCartan 𝔥 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ s : R.cartanSubgroup 𝔥, R.IsRegular (s : G) →
        Real.sqrt |R.weylDiscriminant (s : G)| * ‖Θ (s : R.zeroGroup)‖ ≤
          C * (1 + R.cartanLength (s : G)) ^ growth) :
    ∃ r : ℝ, 0 ≤ r ∧ Integrable (fun g => Θ g * sphericalXiWeight d r g) μ := by
  obtain ⟨L, hL, hLen⟩ := R.exists_cartanLength_le_mul_cartanLength_conj
  refine exists_integrable_mul_sphericalXiWeight_of_cartanEstimates_with_local_weight
    hR d hχ hΘ hGrowthNonneg (fun 𝔥 h𝔥 => ⟨L, hL, fun s x _ => ?_⟩) ?_ hGrowth
  · simpa only [Subgroup.coe_mul, Subgroup.coe_inv] using hLen 𝔥 h𝔥 s (x : G)
  · intro 𝔥 h𝔥
    obtain ⟨μH, hμH, hRight, ν, hComp⟩ := exists_cartanCompatibleMeasure hR h𝔥.1 μ
    obtain ⟨r₀, hr₀, K, hK⟩ := R.exists_normalizedAbsoluteCartanOrbitalIntegral_sphericalXiWeight_bound
      hReg hR hRank h𝔥 d μ μH ν hComp
    exact ⟨r₀, hr₀, μH, hμH, hRight, ν, K, hComp, hK⟩

end Langlands.RealReductive.RealReductiveGroup
