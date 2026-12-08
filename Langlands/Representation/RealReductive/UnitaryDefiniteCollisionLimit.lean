import Langlands.Analysis.Local.CompactFactorizationHaar
import Langlands.Representation.RealReductive.UnitaryCompactCentralizer
import Langlands.Representation.RealReductive.UnitaryCompactFiberIntegral
import Langlands.Representation.RealReductive.UnitaryRegularLimit
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # The orbital derivative limit at definite collision blocks -/

open Filter Function Langlands.QuotientIntegration Langlands.TraceFormula
open MeasureTheory MeasureTheory.Measure Set Topology
open scoped ContDiff Real

namespace Langlands.RealReductive

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {p : ι → ℕ}

local notation "A" => ProductMatrices ι n
local notation "G" q:max => (productUnitaryGroup ι n q)
local notation "Angles" => TorusAngles ι n
local notation "p₀" => definiteSignature ι n
local notation "Z" q:max θ:max => (pointCentralizer ι n q (torusPoint ι n q θ))

private def subgroupCongrContinuous {L : Type*} [Group L] [TopologicalSpace L]
    {H K : Subgroup L} (h : H = K) : H ≃ₜ* K := by
  subst K
  exact ContinuousMulEquiv.refl H

private theorem subgroupCongrContinuous_val {L : Type*} [Group L] [TopologicalSpace L]
    {H K : Subgroup L} (h : H = K) (x : H) :
    (subgroupCongrContinuous h x).val = x.val := by
  subst K
  rfl

/-- In the compact form the trace-normalized mass of the diagonal torus is the
common mass of the regular centralizers. -/
theorem CompactFormMeasures.toReal_torus_univ {θ₀ : Angles} {c : ℝ}
    (N : CompactFormMeasures ι n θ₀ c) :
    (N.torus univ).toReal = c * (2 * π) ^ (Fintype.card ι * n) := by
  obtain ⟨θ, hθ⟩ := (dense_unitaryRegularAngles (ι := ι) (n := n)).nonempty
  let H := Z p₀ θ
  have hK : H = diagonalTorus ι n p₀ :=
    pointCentralizer_torusPoint_eq_diagonalTorus hθ
  let e := subgroupCongrContinuous hK.symm
  let η : Measure H := N.torus.map e
  have he : MeasurableEmbedding (e : diagonalTorus ι n p₀ → H) :=
    e.toHomeomorph.measurableEmbedding
  have hηuniv : η univ = N.torus univ := by
    change (N.torus.map e) univ = N.torus univ
    rw [he.map_apply, preimage_univ]
  have hV : centralizerLie ι n p₀ (angleMatrices ι n θ) = torusLie ι n := by
    rw [torusLie_eq_range_torusAngleMap]
    exact Submodule.ext (mem_centralizerLie_angleMatrices_iff ι n p₀ hθ)
  have hpreimage (S : Set A) :
      e ⁻¹' ((fun h : H => unitaryMatrices ι n p₀ h.val) ⁻¹' S) =
        (fun t : diagonalTorus ι n p₀ => unitaryMatrices ι n p₀ t.val) ⁻¹' S := by
    ext t
    simp only [Set.mem_preimage, e, subgroupCongrContinuous_val]
  have hd : HasTraceDensity ι n η (fun h : H => unitaryMatrices ι n p₀ h.val)
      (centralizerLie ι n p₀ (angleMatrices ι n θ)) c := by
    rw [hV]
    intro b
    convert N.torusDensity b using 1
    funext ε
    dsimp only [η]
    rw [he.map_apply, hpreimage]
  let : SecondCountableTopology A :=
    inferInstanceAs (SecondCountableTopology (ι → Fin n → Fin n → ℂ))
  let : SecondCountableTopology (G p₀) :=
    (isClosedEmbedding_unitaryMatrices (ι := ι) (n := n) (p := p₀))
      |>.isEmbedding.secondCountableTopology
  have hclosed : IsClosed (H : Set (G p₀)) := by
    change IsClosed (twistedCentralizer (MonoidHom.id _) (torusPoint ι n p₀ θ) : Set (G p₀))
    rw [twistedCentralizer_id]
    exact Set.isClosed_centralizer _
  let : CompactSpace (G p₀) := compactSpace_definiteUnitaryGroup
  let : CompactSpace H := isCompact_iff_compactSpace.mp hclosed.isCompact
  let : LocallyCompactSpace (G p₀) := inferInstance
  let : LocallyCompactSpace H := hclosed.locallyCompactSpace
  let : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology _
  let μ : Measure (G p₀) := MeasureTheory.Measure.haar
  have : μ.IsHaarMeasure := by dsimp only [μ]; infer_instance
  have : μ.Regular := by dsimp only [μ]; infer_instance
  have : μ.IsMulRightInvariant := Langlands.CompactFactorization.isMulRightInvariant_of_compactSpace μ
  have : N.torus.IsHaarMeasure := N.torusHaar
  have : η.IsHaarMeasure := e.isHaarMeasure_map N.torus
  have : η.IsMulRightInvariant := Langlands.CompactFactorization.isMulRightInvariant_of_compactSpace η
  have : η.Regular := regular_of_isMulLeftInvariant isCompact_univ
    (by simpa only [interior_univ] using (Set.univ_nonempty : (univ : Set H).Nonempty))
    isCompact_univ.measure_lt_top.ne
  obtain ⟨ν, hν⟩ := compatibleMeasureExists H hclosed μ η
  let M : OrbitMeasures ι n p₀ μ (torusPoint ι n p₀ θ) c :=
    { centralizer := η, density := hd, quotient := ν, compatible := hν }
  rw [← hηuniv]
  exact M.toReal_centralizer_univ_torusPoint ι n p₀ hθ

/-- Interpolate with a smooth cutoff between a local Vandermonde multiple and
the normalized orbital integral on the regular angles. -/
def unitaryOrbitalWithCutoff (μ : Measure (G p)) (c : ℝ) (f : G p → ℂ)
    (F : Angles → ℂ) (b : Angles → ℝ) (θ : Angles) : ℂ :=
  b θ • (vandermonde ι n θ * F θ) + (1 - b θ) • unitaryNormalizedOrbital μ c f θ

/-- The derivative limit formula when every collision block is definite. -/
theorem unitaryOrbitalDerivativeLimit_at_definiteCollisionBlocks (μ : Measure (G p))
    [IsHaarMeasure μ] {c : ℝ} (hc : 0 < c) {f : G p → ℂ}
    (hf : IsTestFunction ι n p f) {θ₀ : Angles} (h : HasDefiniteCollisionBlocks p θ₀)
    (Mz : OrbitMeasures ι n p μ (torusPoint ι n p θ₀) c) (N : CompactFormMeasures ι n θ₀ c) :
    ∃ Φ : Angles → ℂ,
      (∀ θ, vandermonde ι n θ ≠ 0 → ∀ M : OrbitMeasures ι n p μ (torusPoint ι n p θ) c,
        Φ θ = vandermonde ι n θ * orbitalIntegral (torusPoint ι n p θ) M.quotient f) ∧
      ContDiffOn ℝ ∞ Φ {θ | vandermonde ι n θ ≠ 0} ∧
      collisionDerivative ι n θ₀ (vandermonde ι n) θ₀ ≠ 0 ∧
      Tendsto (collisionDerivative ι n θ₀ Φ) (𝓝[{θ | vandermonde ι n θ ≠ 0}] θ₀)
        (𝓝 ((-1 : ℂ) ^ noncompactCollisionCount ι n p θ₀ * (weylRatio ι n p θ₀ : ℂ) *
          collisionDerivative ι n θ₀ (vandermonde ι n) θ₀ * (N.volume : ℂ) *
          orbitalIntegral (torusPoint ι n p θ₀) Mz.quotient f)) := by
  let : CompactSpace (Z p θ₀) := compactSpace_torusPointCentralizer_of_hasDefiniteCollisionBlocks h
  obtain ⟨F, hF, hF₀, hnear⟩ := exists_smooth_mass_mul_unitaryOrbital Mz hf
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnear
  let b : ContDiffBump θ₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let ρ := c * (2 * π) ^ (Fintype.card ι * n)
  have hρ : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos hc (pow_pos Real.two_pi_pos _)).ne'
  let f₀ : Angles → ℂ := fun θ => F θ / (ρ : ℂ)
  let Ψ : Angles → ℂ := fun θ => vandermonde ι n θ * f₀ θ
  let Φ := unitaryOrbitalWithCutoff μ c f f₀ b
  have hf₀ : ContDiff ℝ ∞ f₀ := hF.div_const _
  have hΨ : ContDiff ℝ ∞ Ψ := contDiff_unitaryVandermonde.mul hf₀
  have hb : ContDiff ℝ ∞ (b : Angles → ℝ) := b.contDiff
  refine ⟨Φ, ?_, ?_, collisionDerivative_vandermonde_ne_zero θ₀, ?_⟩
  · intro θ hθ M
    have hreg := unitaryNormalizedOrbital_eq hc hf hθ M
    change b θ • Ψ θ + (1 - b θ) • unitaryNormalizedOrbital μ c f θ = _
    rw [hreg]
    by_cases hz : b θ = 0
    · simp [hz]
    · have hθball : θ ∈ Metric.ball θ₀ r := by
        change θ ∈ Metric.ball θ₀ b.rOut
        rw [← b.support_eq]
        exact hz
      have hΨθ : Ψ θ = vandermonde ι n θ * orbitalIntegral
          (torusPoint ι n p θ) M.quotient f := by
        change vandermonde ι n θ * (F θ / (ρ : ℂ)) = _
        rw [hball hθball c M, M.toReal_centralizer_univ_torusPoint ι n p hθ,
          mul_div_cancel_left₀ _ hρ]
      rw [hΨθ, ← add_smul, show b θ + (1 - b θ) = 1 by ring, one_smul]
  · exact (hb.contDiffOn.smul hΨ.contDiffOn).add
      ((contDiff_const.sub hb).contDiffOn.smul (contDiffOn_unitaryNormalizedOrbital hf))
  · have hEq : Φ =ᶠ[𝓝 θ₀] Ψ := by
      filter_upwards [b.eventuallyEq_one] with θ hbθ
      change b θ = 1 at hbθ
      change b θ • Ψ θ + (1 - b θ) • unitaryNormalizedOrbital μ c f θ = Ψ θ
      simp [hbθ]
    have hD : collisionDerivative ι n θ₀ Φ =ᶠ[𝓝 θ₀] collisionDerivative ι n θ₀ Ψ := by
      unfold collisionDerivative
      filter_upwards [hEq.iteratedFDeriv ℝ (collisionRoots ι n θ₀).card] with θ hθ
      rw [hθ]
    have hcont : Continuous (collisionDerivative ι n θ₀ Ψ) :=
      (hΨ.continuous_iteratedFDeriv (by simp)).eval_const _
    have hVal : collisionDerivative ι n θ₀ Ψ θ₀ =
        (-1 : ℂ) ^ noncompactCollisionCount ι n p θ₀ * (weylRatio ι n p θ₀ : ℂ) *
          collisionDerivative ι n θ₀ (vandermonde ι n) θ₀ * (N.volume : ℂ) *
          orbitalIntegral (torusPoint ι n p θ₀) Mz.quotient f := by
      change collisionDerivative ι n θ₀ (fun θ => vandermonde ι n θ * f₀ θ) θ₀ = _
      rw [collisionDerivative_vandermonde_mul θ₀ hf₀.contDiffAt]
      change collisionDerivative ι n θ₀ (vandermonde ι n) θ₀ * (F θ₀ / (ρ : ℂ)) = _
      rw [hF₀, centralizerMass_eq_compactFormMass_of_hasDefiniteCollisionBlocks h hc Mz N]
      simp only [(hasDefiniteCollisionBlocks_iff θ₀).mp h,
        weylRatio_eq_one_of_hasDefiniteCollisionBlocks h, pow_zero, Complex.ofReal_one,
        one_mul, mul_one, CompactFormMeasures.volume, N.toReal_torus_univ, Complex.ofReal_div]
      simp only [ρ, div_eq_mul_inv]
      ring
    rw [← hVal]
    exact (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (hD.filter_mono nhdsWithin_le_nhds).symm

end

end Langlands.RealReductive
