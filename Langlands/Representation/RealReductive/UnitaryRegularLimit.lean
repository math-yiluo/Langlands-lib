import Langlands.Representation.RealReductive.UnitaryNormalizedOrbital
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The orbital derivative limit at a regular unitary torus point

At a regular point the compact centralizer is the diagonal torus, its volume
ratio is one, and the collision derivative has order zero.
-/

open Filter Function Matrix MeasureTheory MeasureTheory.Measure Set Topology Langlands.TraceFormula
open scoped Classical ContDiff Real

namespace Langlands.RealReductive

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {p : ι → ℕ}

local notation "A" => ProductMatrices ι n
local notation "G" => productUnitaryGroup ι n p
local notation "Angles" => TorusAngles ι n

omit [DecidableEq ι] in
theorem pointCentralizer_torusPoint_eq_diagonalTorus {θ : Angles}
    (hθ : vandermonde ι n θ ≠ 0) :
    pointCentralizer ι n p (torusPoint ι n p θ) = diagonalTorus ι n p := by
  ext g
  rw [mem_pointCentralizer_torusPoint_iff p hθ]
  change (∃ x, circleTorusHom ι n p x = g) ↔
    ∃ x : Multiplicative Angles, torusPoint ι n p x.toAdd = g
  constructor
  · rintro ⟨x, rfl⟩
    choose t ht using fun r => Circle.exp_surjective (x r)
    refine ⟨Multiplicative.ofAdd t, ?_⟩
    rw [torusPoint_eq_circleTorusHom]
    congr 1
    exact funext ht
  · rintro ⟨x, rfl⟩
    exact ⟨fun r => Circle.exp (x.toAdd r), (torusPoint_eq_circleTorusHom ι n p x.toAdd).symm⟩

theorem torusLie_eq_range_torusAngleMap :
    torusLie ι n = LinearMap.range (torusAngleMap ι n) := by
  rw [← Submodule.map_top, ← (Pi.basisFun ℝ (ι × Fin n)).span_eq, Submodule.map_span,
    ← Set.range_comp]
  unfold torusLie
  congr 2
  funext r
  rcases r with ⟨i, k⟩
  ext j s t
  simp only [Function.comp_apply, Pi.basisFun_apply, torusAngleMap_apply]
  by_cases hj : i = j
  · subst j
    by_cases hst : s = t
    · subst t
      by_cases hsk : s = k <;> simp [Pi.single_apply, Prod.mk.injEq, hsk]
    · simp [Matrix.diagonal_apply_ne _ hst]
  · simp [Ne.symm hj, Matrix.diagonal_apply]

omit [DecidableEq ι] in
private theorem traceDensity_measure_univ_eq {H K : Subgroup G} (hK : K = H)
    [CompactSpace H] [SecondCountableTopology H] {V : Submodule ℝ A} {c : ℝ} (hc : 0 < c)
    (μ : @Measure H (borel H)) (ν : @Measure K (borel K))
    (hμ : letI : MeasurableSpace H := borel H; IsHaarMeasure μ)
    (hν : letI : MeasurableSpace K := borel K; IsHaarMeasure ν)
    (hμd : letI : MeasurableSpace H := borel H
      HasTraceDensity ι n μ (fun g => unitaryMatrices ι n p g.val) V c)
    (hνd : letI : MeasurableSpace K := borel K
      HasTraceDensity ι n ν (fun g => unitaryMatrices ι n p g.val) V c)
    (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V)
    (hb : |(Matrix.of fun i j =>
      ∑ τ : ι, (Matrix.trace ((b i).val τ * (b j).val τ)).re).det| ≠ 0) :
    μ Set.univ = ν Set.univ := by
  subst K
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  have := hμ
  have := hν
  let s := haarScalarFactor μ ν
  have hs : μ = s • ν := isMulLeftInvariant_eq_smul μ ν
  let S (ε : ℝ) : Set H := (fun g : H => unitaryMatrices ι n p g.val) ⁻¹'
    ((fun X : V => NormedSpace.exp (X.val : A)) '' {X | ∀ i, |b.repr X i| < ε})
  let C := c * Real.sqrt |(Matrix.of fun i j =>
    ∑ τ : ι, (Matrix.trace ((b i).val τ * (b j).val τ)).re).det|
  have hC : 0 < C := mul_pos hc (Real.sqrt_pos.2 (lt_of_le_of_ne (abs_nonneg _) hb.symm))
  have hlimμ : Tendsto (fun ε : ℝ => (μ (S ε)).toReal / (2 * ε) ^ Module.finrank ℝ V)
      (𝓝[>] 0) (𝓝 C) := hμd b
  have hlimν : Tendsto (fun ε : ℝ => (ν (S ε)).toReal / (2 * ε) ^ Module.finrank ℝ V)
      (𝓝[>] 0) (𝓝 C) := hνd b
  have hlim : Tendsto (fun ε : ℝ => (μ (S ε)).toReal / (2 * ε) ^ Module.finrank ℝ V)
      (𝓝[>] 0) (𝓝 ((s : ℝ) * C)) := by
    apply (tendsto_const_nhds.mul hlimν).congr
    intro ε
    rw [hs, Measure.coe_nnreal_smul_apply, ENNReal.toReal_mul, ENNReal.coe_toReal, mul_div_assoc]
  have heq : s = 1 := by
    apply NNReal.eq
    exact mul_right_cancel₀ hC.ne' ((tendsto_nhds_unique hlim hlimμ).trans (one_mul C).symm)
  rw [hs, heq, one_smul]

theorem CompactFormMeasures.volume_eq_one_of_vandermonde_ne_zero {θ : Angles} {c : ℝ}
    (N : CompactFormMeasures ι n θ c) (hc : 0 < c) (hθ : vandermonde ι n θ ≠ 0) :
    N.volume = 1 := by
  let p₀ := definiteSignature ι n
  let H := pointCentralizer ι n p₀ (torusPoint ι n p₀ θ)
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  let e := torusCoordinatesHomeomorph ι n p₀ hθ
  have : CompactSpace H := e.compactSpace
  have : SecondCountableTopology H := e.symm.secondCountableTopology
  have hK := pointCentralizer_torusPoint_eq_diagonalTorus (p := p₀) hθ
  have hV : centralizerLie ι n p₀ (angleMatrices ι n θ) = torusLie ι n := by
    rw [torusLie_eq_range_torusAngleMap]
    exact Submodule.ext (mem_centralizerLie_angleMatrices_iff ι n p₀ hθ)
  have hνd : HasTraceDensity ι n N.torus (fun t => unitaryMatrices ι n p₀ t.val)
      (centralizerLie ι n p₀ (angleMatrices ι n θ)) c := hV.symm ▸ N.torusDensity
  have hb : |(Matrix.of fun i j =>
      ∑ τ : ι, (Matrix.trace (((torusAngleBasis ι n p₀ hθ) i).val τ *
        ((torusAngleBasis ι n p₀ hθ) j).val τ)).re).det| ≠ 0 := by
    rw [abs_det_trace_torusAngleBasis]
    exact one_ne_zero
  have hmeasure := traceDensity_measure_univ_eq hK.symm hc N.centralizer N.torus
    N.haar N.torusHaar N.density hνd (torusAngleBasis ι n p₀ hθ) hb
  have := N.haar
  have hpos : 0 < N.centralizer Set.univ :=
    isOpen_univ.measure_pos _ (Set.univ_nonempty)
  have hfinite : N.centralizer Set.univ ≠ ⊤ := isCompact_univ.measure_lt_top.ne
  rw [CompactFormMeasures.volume, ← hmeasure, div_self (ENNReal.toReal_pos hpos.ne' hfinite).ne']

omit [DecidableEq ι] in
private theorem collisionRoots_eq_empty_of_vandermonde_ne_zero {θ : Angles}
    (hθ : vandermonde ι n θ ≠ 0) :
    collisionRoots ι n θ = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro r hr
  have hr' := (Finset.mem_filter.mp hr).2
  exact hr'.1.ne ((unitaryVandermonde_ne_zero_iff θ).mp hθ r.1 hr'.2)

omit [DecidableEq ι] in
private theorem noncompactCollisionCount_eq_zero_of_vandermonde_ne_zero {θ : Angles}
    (hθ : vandermonde ι n θ ≠ 0) :
    noncompactCollisionCount ι n p θ = 0 := by
  change (Finset.filter _ Finset.univ).card = 0
  rw [Finset.card_eq_zero]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro r hr
  have hr' := (Finset.mem_filter.mp hr).2
  have he := (unitaryVandermonde_ne_zero_iff θ).mp hθ r.1 hr'.2.2
  exact (not_lt_of_ge hr'.2.1) (he ▸ hr'.1)

private theorem weylRatio_eq_one_of_vandermonde_ne_zero {θ : Angles}
    (hθ : vandermonde ι n θ ≠ 0) :
    weylRatio ι n p θ = 1 := by
  have heq : realStabilizer ι n p θ = complexStabilizer ι n θ := by
    apply Finset.filter_eq_self.mpr
    intro w hw
    have hw' := (Finset.mem_filter.mp hw).2
    intro i k
    rw [(unitaryVandermonde_ne_zero_iff θ).mp hθ i (hw' i k)]
  have hcard : (complexStabilizer ι n θ).card ≠ 0 := by
    refine (Finset.card_pos.mpr ⟨1, ?_⟩).ne'
    simp [complexStabilizer]
  simp only [weylRatio, heq, div_self (Nat.cast_ne_zero.mpr hcard : (_ : ℝ) ≠ 0)]

private theorem collisionDerivative_eq_of_vandermonde_ne_zero {θ : Angles}
    (hθ : vandermonde ι n θ ≠ 0) (F : Angles → ℂ) :
    collisionDerivative ι n θ F = F := by
  funext x
  have apply_zero_order {d : ℕ} (h : d = 0) (v : Fin d → Angles) :
      (iteratedFDeriv ℝ d F x) v = F x := by
    subst d
    exact iteratedFDeriv_zero_apply _
  unfold collisionDerivative
  apply apply_zero_order
  simp only [collisionRoots_eq_empty_of_vandermonde_ne_zero hθ, Finset.card_empty]

/-- The derivative limit formula for a regular reference point. -/
theorem unitaryOrbitalDerivativeLimit_at_regular (μ : Measure G) [IsHaarMeasure μ]
    {c : ℝ} (hc : 0 < c) {f : G → ℂ} (hf : IsTestFunction ι n p f) {θ₀ : Angles}
    (hθ₀ : vandermonde ι n θ₀ ≠ 0) (Mz : OrbitMeasures ι n p μ (torusPoint ι n p θ₀) c)
    (N : CompactFormMeasures ι n θ₀ c) :
    ∃ Φ : Angles → ℂ,
      (∀ θ, vandermonde ι n θ ≠ 0 → ∀ M : OrbitMeasures ι n p μ (torusPoint ι n p θ) c,
        Φ θ = vandermonde ι n θ * orbitalIntegral (torusPoint ι n p θ) M.quotient f) ∧
      ContDiffOn ℝ ∞ Φ {θ | vandermonde ι n θ ≠ 0} ∧
      collisionDerivative ι n θ₀ (vandermonde ι n) θ₀ ≠ 0 ∧
      Tendsto (collisionDerivative ι n θ₀ Φ) (𝓝[{θ | vandermonde ι n θ ≠ 0}] θ₀)
        (𝓝 ((-1 : ℂ) ^ noncompactCollisionCount ι n p θ₀ * (weylRatio ι n p θ₀ : ℂ) *
          collisionDerivative ι n θ₀ (vandermonde ι n) θ₀ * (N.volume : ℂ) *
          orbitalIntegral (torusPoint ι n p θ₀) Mz.quotient f)) := by
  let Φ := unitaryNormalizedOrbital μ c f
  have hΦ := contDiffOn_unitaryNormalizedOrbital (μ := μ) (c := c) hf
  have hD (F : Angles → ℂ) := collisionDerivative_eq_of_vandermonde_ne_zero hθ₀ F
  refine ⟨Φ, fun θ hθ M => unitaryNormalizedOrbital_eq hc hf hθ M, hΦ, ?_, ?_⟩
  · rw [hD]
    exact hθ₀
  · have hcont : Tendsto Φ (𝓝[{θ | vandermonde ι n θ ≠ 0}] θ₀) (𝓝 (Φ θ₀)) :=
      hΦ.continuousOn θ₀ hθ₀
    simpa only [hD, noncompactCollisionCount_eq_zero_of_vandermonde_ne_zero (p := p) hθ₀,
      weylRatio_eq_one_of_vandermonde_ne_zero (p := p) hθ₀, pow_zero,
      N.volume_eq_one_of_vandermonde_ne_zero hc hθ₀, Complex.ofReal_one, one_mul, mul_one,
      ← unitaryNormalizedOrbital_eq hc hf hθ₀ Mz] using hcont

end

end Langlands.RealReductive
