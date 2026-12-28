import Langlands.Endoscopy.LieKernel.DiscriminantIntegrability
import Langlands.Endoscopy.LieKernel.WeylProof
import Langlands.Endoscopy.LieKernel.RegularProof
import Langlands.Endoscopy.LieKernel.OrbitalVariation
import Langlands.Endoscopy.LieKernel.CartanProper
import Langlands.Endoscopy.LieKernel.InvariantPairingBaseChange
import Langlands.GroupScheme.Reductive.InvariantFormExistence
import Langlands.HarmonicAnalysis.AdditiveCharacterExists
import Langlands.Representation.Hecke.TestFunction
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Ambient logarithmic discriminant integrability from the orbital bound -/

noncomputable section
open scoped Topology NNReal ENNReal Classical

namespace Langlands.Endoscopy.LieKernel.DiscriminantIntegrability

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology HarmonicAnalysis MeasureTheory Filter
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

variable {F : Type u} [Field F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

set_option maxHeartbeats 1200000 in
/-- Descend an invariant form from the split group over the algebraic closure. -/
theorem pairing_exists (hG : IsConnectedReductive G) : Nonempty (Pairing G) := by
  let K := AlgebraicClosure F
  let M := (GroupScheme.baseChange (algebraBaseMap F K)).obj G
  have : IsAffineHom M.X.hom := by
    change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap F K))
    infer_instance
  have : LocallyOfFiniteType M.X.hom := by
    change LocallyOfFiniteType (Limits.pullback.snd G.X.hom (algebraBaseMap F K))
    infer_instance
  have : Smooth G.X.hom := hG.smooth
  obtain ⟨T, t, ht⟩ := maximalTorusExistence F G
  let p := RegularCartan.pinning K hG t ht
  obtain ⟨B, hs, hn, hi⟩ := InvariantFormExistence.exists_invariantForm (G := M) p.toSplitPinning
  obtain ⟨P, -⟩ := exists_pairing_of_baseChange (M := G) B hs hn hi
    (I := Empty) Empty.elim Empty.elim Empty.elim fun i => i.elim
  exact ⟨P⟩

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {ψ : UnitaryAdditiveCharacter F}

/-- The auxiliary measures for Weyl integration do not require Fourier inversion of orbits. -/
theorem measures_exist (hG : IsConnectedReductive G) (ψ : UnitaryAdditiveCharacter F) :
    ∃ P : Kernel G ψ, CoherentMeasures G P.dg P.measures := by
  obtain ⟨B⟩ := pairing_exists hG
  have : LocallyCompactSpace (rationalPoints G) := rationalPoint_locallyCompactSpace F G
  let dg : Ambient G := ⟨Measure.haar, inferInstance⟩
  obtain ⟨m, hm, -⟩ := (orbitMeasures G hG ψ B).2 dg
  exact ⟨⟨B, dg, m, 0⟩, hm⟩

/-- The weight with the prescribed extension by zero. -/
def weight (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (n : ℕ) (x : Space G) : ℝ :=
  if Regular G x then
    max 1 (-Real.log (LocalField.residueNormalizedAbsoluteValue F (lieDiscriminant F x))) ^ n
  else 0

/-- The ambient integrand. -/
def quotient (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (n : ℕ) (x : Space G) : ℝ :=
  weight G n x / lieDiscriminantFactor F x

section
omit [CharZero F]

lemma weight_nonneg (n : ℕ) (x : Space G) : 0 ≤ weight G n x := by
  unfold weight
  split
  · exact pow_nonneg (le_max_of_le_left zero_le_one) _
  · exact le_rfl

lemma quotient_nonneg (n : ℕ) (x : Space G) : 0 ≤ quotient G n x :=
  div_nonneg (weight_nonneg n x) (Real.sqrt_nonneg _)

lemma quotient_zero (n : ℕ) (x : Space G) (hx : ¬Regular G x) : quotient G n x = 0 := by
  simp [quotient, weight, hx]

lemma quotient_invariant (n : ℕ) (g : rationalPoints G) (x : Space G) :
    quotient G n (g • x) = quotient G n x := by
  unfold quotient weight lieDiscriminantFactor
  rw [regular_smul_iff g x, LeviDescentActual.lieDiscriminant_smul_rational]

end

lemma quotient_local (hG : IsConnectedReductive G) (n : ℕ) (x : Space G) (hx : Regular G x) :
    ∀ᶠ y in 𝓝 x, quotient G n y = quotient G n x := by
  filter_upwards [((RegularProof.regular.1 G hG).2.2 x hx).2] with y hy
  have he := congrArg (fun r : ℝ => r ^ 2) hy.2.1
  simp only [lieDiscriminantFactor, Real.sq_sqrt (AbsoluteValue.nonneg _ _)] at he
  simp only [quotient, weight, hy.1, hx, ite_true, hy.2.1, he]

lemma quotient_measurable (hG : IsConnectedReductive G) (n : ℕ) : Measurable (quotient G n) := by
  let s := {x | Regular G x}
  have hc : ContinuousOn (quotient G n) s := fun x hx =>
    (continuousAt_const.congr (EventuallyEq.symm (quotient_local hG n x hx))).continuousWithinAt
  have he : quotient G n = s.piecewise (quotient G n) (fun _ => 0) := by
    funext x
    by_cases hx : x ∈ s
    · exact (Set.piecewise_eq_of_mem _ _ _ hx).symm
    · rw [Set.piecewise_eq_of_notMem _ _ _ hx, quotient_zero n x hx]
  rw [he]
  exact hc.measurable_piecewise continuous_const.continuousOn
    (RegularProof.regular.1 G hG).1.measurableSet

private lemma cancel_factor {a d c w : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hw : 0 ≤ w) {J h : ℂ} (hJ : ‖J‖ ≤ c) (hh : ‖h‖ ≤ w / d) :
    ‖((a * d : ℝ) : ℂ) * J * h‖ ≤ a * c * w := by
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg ha hd)]
  have hc := (norm_nonneg J).trans hJ
  calc
    a * d * ‖J‖ * ‖h‖ ≤ a * d * c * (w / d) := by gcongr
    _ = a * c * (d * (w / d)) := by ring
    _ ≤ a * c * w := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg ha hc)
      rcases hd.eq_or_lt with h0 | hp
      · simpa [← h0] using hw
      · rw [mul_div_cancel₀ _ hp.ne']

variable (n : ℕ)
  (hcart : ∀ y : Space G, Regular G y → ∀ dZ : Measure (Cartan G y), dZ.IsAddHaarMeasure →
    ∀ L : Set (Cartan G y), IsCompact L → IntegrableOn (fun z => weight G n z.val) L dZ)

include hcart in
/-- The bound for one Cartan integral is independent of the truncation. -/
theorem cartan_bound (hG : IsConnectedReductive G) (P : Kernel G ψ)
    (hcoh : CoherentMeasures G P.dg P.measures) (N : P.Normalization)
    (f : SchwartzBruhat (Space G)) (c : ℝ) (hc : ∀ x, Regular G x → ‖P.J x f‖ ≤ c)
    (y : Space G) (hy : Regular G y) :
    ∃ A : ℝ, ∀ h : Space G → ℂ, (∀ z, ‖h z‖ ≤ quotient G n z) →
      ‖∫ z : Cartan G y, (↑(N.b z.val / N.a * lieDiscriminantFactor F z.val) : ℂ) *
        P.J z.val f * h z.val ∂P.dZ y‖ ≤ A := by
  let s := tsupport (fun z : Cartan G y => P.J z.val f)
  have hs : IsCompact s :=
    (P.J_cartan_hasCompactSupport CartanProper.cartanProperness hG f hy).isCompact
  have hZ := (WeylConcrete.isAddHaarMeasure_dZ_dQ P hy).1
  have hI := (integrable_indicator_iff (isClosed_tsupport _).measurableSet).2
    (hcart y hy (P.dZ y) hZ s hs)
  have hM := hI.const_mul (N.b y / N.a * c)
  refine ⟨_, fun h hh => norm_integral_le_of_norm_le hM ?_⟩
  filter_upwards [((RegularProof.regular.1 G hG).2.2 y hy).1 (P.dZ y) hZ] with z hz
  by_cases hzs : z ∈ s
  · have he := WeylDensity.b_eq_of_cartan_eq P N hcoh hy hz.1
      ((WeylCartanFacts.cartan_eq_iff_torus_eq hy hz.1).mpr hz.2)
    rw [Set.indicator_of_mem hzs, he]
    exact cancel_factor (div_nonneg (N.toralPositive _ hy).le N.positive.le)
      (Real.sqrt_nonneg _) (weight_nonneg _ _) (hc _ hz.1) (hh _)
  · have h0 : P.J z.val f = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun v : Cartan G y => P.J v.val f) hzs
    rw [Set.indicator_of_notMem hzs, h0, mul_zero, zero_mul, norm_zero, mul_zero]

include hcart in
/-- Uniform estimate for a Weyl sum with a multiplier dominated by the ambient integrand. -/
theorem weyl_bound (hB : OrbitalBoundStatement.{u}) (hG : IsConnectedReductive G)
    (P : Kernel G ψ) (hcoh : CoherentMeasures G P.dg P.measures) (N : P.Normalization)
    (C : Cartans G) (f : SchwartzBruhat (Space G)) :
    ∃ A : ℝ, ∀ h : Space G → ℂ, (∀ z, ‖h z‖ ≤ quotient G n z) → ∀ v : ℂ,
      P.WeylSum C (fun z => (↑(N.b z / N.a * lieDiscriminantFactor F z) : ℂ) *
        P.J z f * h z) v → ‖v‖ ≤ A := by
  obtain ⟨c, -, hc⟩ := Kernel.J_bounded hB hG C P hcoh f
  choose A hA using fun i => cartan_bound n hcart hG P hcoh N f c hc (C.point i) (C.regular i)
  refine ⟨∑ i, ‖(weylOrder G (C.point i) : ℂ)⁻¹‖ * A i, fun h hh v hv => ?_⟩
  rw [hv.2]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hA i h hh) (norm_nonneg _)

include hcart in
set_option maxHeartbeats 600000 in
/-- On a compact open set, apply Weyl integration to successive sublevels of the quotient. -/
theorem integrableOn_clopen (hB : OrbitalBoundStatement.{u}) (hG : IsConnectedReductive G)
    (P : Kernel G ψ) (hcoh : CoherentMeasures G P.dg P.measures) (hdx : P.dx.IsAddHaarMeasure)
    {U : Set (Space G)} (hU : IsClopen U) (hUc : IsCompact U) :
    IntegrableOn (quotient G n) U P.dx := by
  obtain ⟨C⟩ := (cartans G hG).1
  obtain ⟨N⟩ := (RegularProof.regular.2 G hG ψ P hcoh).1
  let f : SchwartzBruhat (Space G) := Hecke.TestFunction.characteristic hU hUc
  obtain ⟨A, hA⟩ := weyl_bound n hcart hB hG P hcoh N C f
  let s := fun R : ℝ => {x | quotient G n x ≤ R}
  have hcov : AECover (P.dx.restrict U) atTop s :=
    ⟨ae_of_all _ fun x => eventually_ge_atTop (quotient G n x),
      fun _ => measurableSet_le (quotient_measurable hG n) measurable_const⟩
  have hi : ∀ R, IntegrableOn (quotient G n) (s R) (P.dx.restrict U) := by
    intro R
    have : IsFiniteMeasure (P.dx.restrict U) := isFiniteMeasure_restrict.mpr hUc.measure_lt_top.ne
    refine IntegrableOn.of_bound (measure_lt_top _ _)
      (quotient_measurable hG n).aestronglyMeasurable R ?_
    filter_upwards [ae_restrict_mem (hcov.measurableSet R)] with x hx
    rw [Real.norm_of_nonneg (quotient_nonneg _ _)]
    exact hx
  refine hcov.integrable_of_integral_bounded_of_nonneg_ae A hi
    (ae_of_all _ (quotient_nonneg n)) (Eventually.of_forall fun R => ?_)
  let cut : ℝ → ℂ := fun r => if r ≤ R then (r : ℂ) else 0
  let h := fun x => cut (quotient G n x)
  have hh : ∀ z, ‖h z‖ ≤ quotient G n z := by
    intro z
    dsimp [h, cut]
    split
    · rw [Complex.norm_real, Real.norm_of_nonneg (quotient_nonneg n z)]
    · rw [norm_zero]
      exact quotient_nonneg _ _
  have he : (fun x => f.val x * h x) =
      U.indicator (fun x => (((s R).indicator (quotient G n) x : ℝ) : ℂ)) := by
    funext x
    change U.indicator (fun _ => (1 : ℂ)) x * h x = _
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx, one_mul, Set.indicator_of_mem hx]
      by_cases hs : x ∈ s R
      · exact (ite_eq_left hs).trans (congrArg Complex.ofReal (Set.indicator_of_mem hs _).symm)
      · rw [Set.indicator_of_notMem hs, Complex.ofReal_zero]
        exact ite_eq_right hs
    · rw [Set.indicator_of_notMem hx, zero_mul, Set.indicator_of_notMem hx]
  have hm := hU.isClosed.measurableSet
  have hint : Integrable (fun x => f.val x * h x) P.dx := by
    rw [he, integrable_indicator_iff hm]
    exact ((hi R).integrable_indicator (hcov.measurableSet R)).ofReal
  have hw := (weyl G hG ψ P hcoh).2 N C f h
    (fun g z => congrArg cut (quotient_invariant n g z))
    (fun z hz => by simp [h, cut, quotient_zero n z hz])
    (fun z hz => (quotient_local hG n z hz).mono fun _ heq => congrArg cut heq) hint
  have hbound := hA h hh _ hw
  rw [he, integral_indicator hm, integral_complex_ofReal, integral_indicator (hcov.measurableSet R),
    Complex.norm_real, Real.norm_eq_abs] at hbound
  exact (le_abs_self _).trans hbound

include hcart in
/-- The estimate is independent of the normalization of additive Haar measure. -/
theorem ambient (hB : OrbitalBoundStatement.{u}) (hG : IsConnectedReductive G)
    (dX : Measure (Space G)) (hdX : dX.IsAddHaarMeasure) (K : Set (Space G)) (hK : IsCompact K) :
    IntegrableOn (quotient G n) K dX := by
  obtain ⟨ψ⟩ := nonempty_unitaryAdditiveCharacter F
  obtain ⟨P, hcoh⟩ := measures_exist hG ψ
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalAddGroup F (Space G)
  obtain ⟨_, _⟩ := space_t2_locallyCompact (G := G)
  have := secondCountableTopology_of_finiteDimensional F (Space G)
  have := compactOpenExhaustion_of_finiteDimensional F (Space G)
  have hdx : P.dx.IsAddHaarMeasure := isAddHaarMeasure_selfDualMeasure
    (UnitConjugation.isSelfDualBicharacter_pairingCharacter ψ P.pairing.symmetric P.pairing.nonsingular)
  obtain ⟨U, hUc, hUo, hKU⟩ := CompactOpenExhaustion.exists_superset _ hK
  have hi := integrableOn_clopen n hcart hB hG P hcoh hdx ⟨hUc.isClosed, hUo⟩ hUc
  unfold IntegrableOn
  rw [Measure.isAddLeftInvariant_eq_smul dX P.dx, Measure.restrict_smul]
  exact Integrable.smul_measure_nnreal (hi.mono_set hKU)

end Langlands.Endoscopy.LieKernel.DiscriminantIntegrability
