import Langlands.Endoscopy.LieKernel.OrbitDensityBoundReduction
import Langlands.Endoscopy.LieKernel.DensityReductionProof
import Langlands.Endoscopy.LieKernel.RegularLocusProof
import Langlands.Endoscopy.LieKernel.FourierProof
import Langlands.Endoscopy.Weighted.ToralOrbitClosed
import Langlands.Analysis.Local.OpenImageKernelWeilData
import Langlands.Group.GL.LeviCentralQuotientMeasure
import Langlands.Representation.Plancherel.ParabolicCharacterDecayProof

/-! # Truncated integration for the Fourier discriminant estimate -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel.OrbitDensityBoundReduction

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology HarmonicAnalysis MeasureTheory Filter _root_.Topology
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances
open HarishChandraSchwartz (rationalHeight rationalHeight_inv)
open HarmonicAnalysis.UnitConjugation QuotientIntegration Function

universe u

set_option synthInstance.maxHeartbeats 100000

section Tests
variable {E : Type*} [TopologicalSpace E]

private theorem normTest (f : SchwartzBruhat E) :
    ∃ h : SchwartzBruhat E, ∀ v, h.val v = (‖f.val v‖ : ℂ) := by
  exact ⟨⟨fun v => (‖f.val v‖ : ℂ), f.locallyConstant.comp (fun a => (‖a‖ : ℂ)),
    f.hasCompactSupport.comp_left (g := fun a => (‖a‖ : ℂ)) (by simp)⟩, fun _ => rfl⟩

private theorem unitTest [T2Space E] [LocallyCompactSpace E] [TotallyDisconnectedSpace E]
    [MeasurableSpace E] [BorelSpace E] (mE : Measure E) [mE.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts mE] {x : E} {U : Set E} (hU : U ∈ 𝓝 x) :
    ∃ b : SchwartzBruhat E, support b.val ⊆ U ∧ (∫ y, b.val y ∂mE) = 1 := by
  obtain ⟨K, hKc, hK, hx, hKU⟩ := exists_compact_clopen hU
  have hpos := Measure.measure_pos_of_mem_nhds mE (hK.isOpen.mem_nhds hx)
  have hne : (mE.real K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (ENNReal.toReal_pos hpos.ne' hKc.measure_lt_top.ne).ne'
  let t := Hecke.TestFunction.characteristic hK hKc
  refine ⟨(mE.real K : ℂ)⁻¹ • t, fun v hv => ?_, ?_⟩
  · by_contra hvU
    have hvK : v ∉ K := fun h => hvU (hKU h)
    exact hv (show (mE.real K : ℂ)⁻¹ * t.val v = 0 by
      simp [t, Hecke.TestFunction.characteristic_apply, hvK])
  · change (∫ y, (mE.real K : ℂ)⁻¹ * t.val y ∂mE) = 1
    have ht : t.val = K.indicator (fun _ => (1 : ℂ)) := by
      ext v
      by_cases hv : v ∈ K <;> simp [t, Hecke.TestFunction.characteristic_apply, hv]
    rw [integral_const_mul, ht, integral_indicator hK.isOpen.measurableSet, setIntegral_const,
      Complex.real_smul, mul_one, inv_mul_cancel₀ hne]

private theorem integrate_on_support [MeasurableSpace E] {mE : Measure E}
    {b : SchwartzBruhat E} (hb : (∫ y, b.val y ∂mE) = 1)
    {c : ℂ} {φ : E → ℂ} (h : ∀ y ∈ support b.val, φ y = c) :
    (∫ y, b.val y * φ y ∂mE) = c := by
  have he : (fun y => b.val y * φ y) = fun y => b.val y * c := by
    funext y
    by_cases hy : b.val y = 0
    · simp [hy]
    · rw [h y hy]
  rw [he, integral_mul_const, hb, one_mul]

/-- A continuous kernel between compactly supported factors can be transposed. -/
private theorem transpose [T2Space E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {D : Type*} [TopologicalSpace D] [T2Space D]
    [MeasurableSpace D] [BorelSpace D] [SecondCountableTopology D]
    (mE : Measure E) (mD : Measure D) [IsFiniteMeasureOnCompacts mE]
    [IsFiniteMeasureOnCompacts mD] [SFinite mE] [SFinite mD]
    {b : E → ℂ} {w : D → ℂ} (hb : Continuous b) (hbc : HasCompactSupport b)
    (hw : Continuous w) (hwc : HasCompactSupport w) (k : E → D → ℂ)
    (hk : Continuous (uncurry k)) :
    (∫ y, b y * (∫ g, w g * k y g ∂mD) ∂mE) = ∫ g, w g * (∫ y, b y * k y g ∂mE) ∂mD := by
  have hint : Integrable (uncurry fun y g => b y * (w g * k y g)) (mE.prod mD) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (hb.comp continuous_fst).mul ((hw.comp continuous_snd).mul hk)
    · refine HasCompactSupport.intro (hbc.isCompact.prod hwc.isCompact) fun p hp => ?_
      change b p.1 * (w p.2 * k p.1 p.2) = 0
      by_cases h : p.1 ∈ tsupport b
      · rw [image_eq_zero_of_notMem_tsupport (show p.2 ∉ tsupport w from fun t => hp ⟨h,t⟩),
          zero_mul, mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport h, zero_mul]
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap hint]
  exact integral_congr_ae (Eventually.of_forall fun g =>
    integral_congr_ae (Eventually.of_forall fun y => mul_left_comm _ _ _))

end Tests

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {ψ : UnitaryAdditiveCharacter F}

/-- Fixing the compact support before applying Howe finiteness gives simultaneous
local constancy in the first argument, independently of the depth of the test. -/
private theorem common_patch (hH : LieTrace.OrbitalHoweStatement.{u})
    (hO : OrbitalsStatement.{u}) (hG : IsConnectedReductive G) (P : Kernel G ψ)
    (hc : CoherentMeasures G P.dg P.measures) (x : Space G) (hx : Regular G x)
    (r : AddSubgroup (Space G)) (hr : IsCompact (r : Set (Space G))) :
    ∀ᶠ y in 𝓝 x, ∀ f : SchwartzBruhat (Space G), support f.val ⊆ r →
      P.J y (P.hat f) = P.J x (P.hat f) := by
  have := IsModuleTopology.isTopologicalAddGroup F (Space G)
  have := t2Space_of_finiteDimensional F (Space G)
  have := locallyCompactSpace_of_finiteDimensional F (Space G)
  have := secondCountableTopology_of_finiteDimensional F (Space G)
  have := compactOpenExhaustion_of_finiteDimensional F (Space G)
  have he := isSelfDualBicharacter_pairingCharacter ψ P.pairing.symmetric P.pairing.nonsingular
  have : P.dx.IsAddHaarMeasure := isAddHaarMeasure_selfDualMeasure he
  obtain ⟨hconv, ho⟩ := hO G hG ψ P hc
  obtain ⟨K, hK, hxK⟩ := exists_compact_mem_nhds x
  choose D hD using DensityReduction.exists_dual_J P hconv
  let A := he.annihilator (r : Set (Space G))
  have hfin := hH G P hG hconv K ⟨K, hK, fun y hy => ⟨1, by rwa [one_smul]⟩⟩
    (fun y => D y.val) (fun y f => hD y.val f) A (he.isOpen_annihilator hr)
  obtain ⟨n, q, s, hs⟩ := DensityReduction.exists_generator_expansion
    (S := latticeInvariantTests A) (fun y : K => (D y.val).comp (latticeInvariantTests A).subtype)
    hfin
  have hj : ∀ y ∈ K, ∀ f ∈ latticeInvariantTests A,
      P.J y f = ∑ i, P.J y (s i).val * P.J (q i).val f := by
    intro y hy f hf
    simpa [hD] using hs ⟨y,hy⟩ ⟨f,hf⟩
  have hl : ∀ᶠ y in 𝓝 x, ∀ i, P.J y (s i).val = P.J x (s i).val :=
    eventually_all.mpr fun i => (ho (s i).val).2.1 x hx
  filter_upwards [hxK, hl] with y hy heq
  intro f hf
  have hmem : P.hat f ∈ latticeInvariantTests A :=
    fun t ht w => bicharacterFourierSB_annihilatorInvariant P.dx he r f hf t ht w
  rw [hj y hy _ hmem, hj x (mem_of_mem_nhds hxK) _ hmem]
  exact Finset.sum_congr rfl fun i _ => by rw [heq]

section Fibres
omit [CharZero F]

/-- The Weil formula puts a group weight on an orbit by averaging it along each
stabilizer fibre. -/
private theorem unfold_weight (P : Kernel G ψ) (v : Space G) (hv : Regular G v)
    {w : rationalPoints G → ℂ} (hw : Continuous w) (hwc : HasCompactSupport w)
    (f : SchwartzBruhat (Space G)) :
    (∫ g, w g * f.val (g⁻¹ • v) ∂P.dg.val) =
      ∫ q, quotientAverage (torus G v) (P.measures v hv).dh w q *
        ActionOrbital.orbitFunction (rationalPoints G) v f.val q ∂(P.measures v hv).ν := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : ContinuousSMul (rationalPoints G) (Space G) := RationalLie.adjoint_continuous G
  let a := fun g : rationalPoints G => f.val (g⁻¹ • v)
  have ha : Continuous a := f.continuous.comp (continuous_inv.smul continuous_const)
  rw [← (P.measures v hv).compat.integral_formula (fun g => w g * a g)
    (hw.mul ha) (HasCompactSupport.mul_right (f' := a) hwc)]
  apply integral_congr_ae
  refine Eventually.of_forall fun q => ?_
  induction q using Quotient.inductionOn with
  | h g =>
    dsimp only
    rw [quotientAverage_mk, quotientAverage_mk, ← integral_mul_const]
    apply integral_congr_ae
    refine Eventually.of_forall fun t => ?_
    change w (t.val * g) * f.val ((t.val * g)⁻¹ • v) = w (t.val * g) * f.val (g⁻¹ • v)
    rw [mul_inv_rev, mul_smul, MulAction.mem_stabilizer_iff.mp ((torus G v).inv_mem t.prop)]

private theorem cutoff_eq (P : Kernel G ψ) (y : Space G) (hy : Regular G y)
    {w : rationalPoints G → ℂ} (hw : Continuous w) (hwc : HasCompactSupport w)
    (f : SchwartzBruhat (Space G))
    (h : ∀ g : rationalPoints G, f.val (g⁻¹ • y) ≠ 0 →
      ∃ t : torus G y, (∫ s : torus G y, w (s.val * (t.val * g)) ∂(P.measures y hy).dh) = 1) :
    P.J y f = (lieDiscriminantFactor F y : ℂ) * ∫ g, w g * f.val (g⁻¹ • y) ∂P.dg.val := by
  rw [unfold_weight P y hy hw hwc f]
  simp only [Kernel.J, hy, ↓reduceDIte, ActionOrbital.orbitalIntegral]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun q => ?_
  induction q using Quotient.inductionOn with
  | h g =>
    change f.val (g⁻¹ • y) =
      orbitAverage (torus G y) (P.measures y hy).dh w g * f.val (g⁻¹ • y)
    by_cases hg : f.val (g⁻¹ • y) = 0
    · rw [hg, mul_zero]
    obtain ⟨t, ht⟩ := h g hg
    rw [← orbitAverage_left_mul _ _ w t g, show orbitAverage (torus G y)
      (P.measures y hy).dh w (t.val * g) = 1 from ht, one_mul]

/-- After inversion, a bound for the torus averages gives an ordinary orbital
integral of the absolute value. -/
private theorem cutoff_le (P : Kernel G ψ) (hconv : P.Converges)
    (v : Space G) (hv : Regular G v) {w : rationalPoints G → ℂ} (hw : Continuous w)
    (hwc : HasCompactSupport w) (f a : SchwartzBruhat (Space G))
    (ha : ∀ v, a.val v = (‖f.val v‖ : ℂ)) (R : ℝ)
    (h : ∀ g : rationalPoints G, ‖∫ t : torus G v, w (t.val * g) ∂(P.measures v hv).dh‖ ≤ R) :
    lieDiscriminantFactor F v * ‖∫ g, w g * f.val (g⁻¹ • v) ∂P.dg.val‖ ≤ R * ‖P.J v a‖ := by
  let A := ActionOrbital.orbitFunction (rationalPoints G) v f.val
  let ν := (P.measures v hv).ν
  have hnorm : ActionOrbital.orbitFunction (rationalPoints G) v a.val =
      fun q => (‖A q‖ : ℂ) := by
    funext q
    induction q using Quotient.inductionOn with
    | h g => exact ha _
  have hd : 0 ≤ lieDiscriminantFactor F v := Real.sqrt_nonneg _
  have hJ : ‖P.J v a‖ = lieDiscriminantFactor F v * ∫ q, ‖A q‖ ∂ν := by
    simp only [Kernel.J, hv, ↓reduceDIte, ActionOrbital.orbitalIntegral, hnorm,
      integral_complex_ofReal, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg hd, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  rw [unfold_weight P v hv hw hwc f, hJ, mul_left_comm R, ← integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ hd
  refine norm_integral_le_of_norm_le ((hconv v hv f).norm.const_mul R) ?_
  refine Eventually.of_forall fun q => ?_
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  induction q using Quotient.inductionOn with
  | h g => exact h g

end Fibres

/-- Transpose the two orbital variables under the truncation. -/
private theorem transpose_weight (P : Kernel G ψ) (x : Space G) (hx : Regular G x)
    {w : rationalPoints G → ℂ} (hw : Continuous w) (hwc : HasCompactSupport w)
    (b h : SchwartzBruhat (Space G)) :
    (∫ y, b.val y * (∫ g, w g * (P.hat h).val (g⁻¹ • y) ∂P.dg.val) ∂P.dx) =
      ∫ v, h.val v * (∫ g, w g⁻¹ * (P.hat b).val (g⁻¹ • v) ∂P.dg.val) ∂P.dx := by
  have := IsModuleTopology.isTopologicalAddGroup F (Space G)
  have := t2Space_of_finiteDimensional F (Space G)
  have := locallyCompactSpace_of_finiteDimensional F (Space G)
  have := secondCountableTopology_of_finiteDimensional F (Space G)
  have := rationalPoint_t2Space F G
  have := rationalPoint_locallyCompactSpace F G
  have := P.dg.prop
  have : P.dg.val.IsMulRightInvariant := (P.measures x hx).compat.isMulRightInvariant
  have : P.dg.val.IsInvInvariant := Langlands.isInvInvariant_of_isMulRightInvariant P.dg.val
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : ContinuousSMul (rationalPoints G) (Space G) := RationalLie.adjoint_continuous G
  obtain ⟨hhaar, hhat, -⟩ := FourierProof.testFourier G ψ P
  have he := isSelfDualBicharacter_pairingCharacter ψ P.pairing.symmetric P.pairing.nonsingular
  have ht (b h : SchwartzBruhat (Space G)) {w : rationalPoints G → ℂ} (hw : Continuous w)
      (hwc : HasCompactSupport w) := transpose P.dx P.dg.val b.continuous b.hasCompactSupport
        hw hwc (fun y g => (P.hat h).val (g⁻¹ • y))
          ((P.hat h).continuous.comp (continuous_snd.inv.smul continuous_fst))
  rw [ht b h hw hwc, ht h b (w := fun g => w g⁻¹) (hw.comp continuous_inv)
    (hwc.comp_homeomorph (Homeomorph.inv _))]
  rw [← integral_inv_eq_self (fun g => w g⁻¹ *
    ∫ v, h.val v * (P.hat b).val (g⁻¹ • v) ∂P.dx) P.dg.val]
  apply integral_congr_ae
  refine Eventually.of_forall fun g => ?_
  simp only [inv_inv]
  congr 1
  let e := pairingCharacter ψ P.pairing.form
  have hke : Continuous (uncurry fun y v => e v (g⁻¹ • y)) :=
    he.isLocallyConstant.continuous.comp
      (continuous_snd.prodMk ((continuous_const (y := g⁻¹)).smul continuous_fst))
  have hswap (y v : Space G) : e v (g⁻¹ • y) = e y (g • v) := by
    change pairingCharacter ψ P.pairing.form v (g⁻¹ • y) = _
    rw [he.symm v (g⁻¹ • y)]
    change ψ.complex (P.pairing.form (g⁻¹ • y) v) = ψ.complex (P.pairing.form y (g • v))
    exact congrArg ψ.complex (by
      simpa only [smul_inv_smul] using (P.pairing.invariant g (g⁻¹ • y) v).symm)
  have hhat' (f : SchwartzBruhat (Space G)) (y : Space G) :
      (P.hat f).val y = ∫ v, f.val v * e v y ∂P.dx := by
    rw [hhat]
    exact integral_congr_ae (Eventually.of_forall fun v => mul_comm _ _)
  simp_rw [hhat']
  change (∫ y, b.val y * (∫ v, h.val v * e v (g⁻¹ • y) ∂P.dx) ∂P.dx) =
    ∫ v, h.val v * (∫ y, b.val y * e y (g • v) ∂P.dx) ∂P.dx
  rw [transpose P.dx P.dx b.continuous b.hasCompactSupport h.continuous h.hasCompactSupport _ hke]
  simp_rw [hswap]

/-- The transposed integral against an arbitrary test of mass at most one
in absolute value on one discriminant level. -/
private theorem integrated_cutoff_le (P : Kernel G ψ) (hconv : P.Converges)
    (z : Space G) (h f a : SchwartzBruhat (Space G))
    (hh : (∫ v, ‖h.val v‖ ∂P.dx) ≤ 1)
    (hs : ∀ v ∈ support h.val, Regular G v ∧
      lieDiscriminantFactor F v = lieDiscriminantFactor F z)
    (ha : ∀ v, a.val v = (‖f.val v‖ : ℂ)) (C : ℝ) (hC : 0 < C)
    (hJ : ∀ v, Regular G v → ‖P.J v a‖ ≤ C)
    {w : rationalPoints G → ℂ} (hw : Continuous w) (hwc : HasCompactSupport w)
    (R : ℝ) (hR : 0 ≤ R)
    (hg : ∀ v (hv : Regular G v) (g : rationalPoints G),
      ‖∫ t : torus G v, w (t.val * g) ∂(P.measures v hv).dh‖ ≤ R) :
    lieDiscriminantFactor F z *
      ‖∫ v, h.val v * (∫ g, w g * f.val (g⁻¹ • v) ∂P.dg.val) ∂P.dx‖ ≤ R * C := by
  have := IsModuleTopology.isTopologicalAddGroup F (Space G)
  have := t2Space_of_finiteDimensional F (Space G)
  have := locallyCompactSpace_of_finiteDimensional F (Space G)
  have : P.dx.IsAddHaarMeasure := (FourierProof.testFourier G ψ P).1
  have hi : Integrable h.val P.dx :=
    h.continuous.integrable_of_hasCompactSupport h.hasCompactSupport
  have hd : ‖(lieDiscriminantFactor F z : ℂ)‖ = lieDiscriminantFactor F z := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    apply abs_of_nonneg
    exact Real.sqrt_nonneg _
  rw [← hd, ← norm_mul, ← integral_const_mul]
  refine le_trans (norm_integral_le_of_norm_le (hi.norm.mul_const (R * C)) ?_) ?_
  · refine Eventually.of_forall fun v => ?_
    rw [norm_mul, hd, norm_mul, mul_left_comm]
    by_cases hv : h.val v = 0
    · simp [hv]
    obtain ⟨hv', hdv⟩ := hs v hv
    rw [← hdv]
    exact mul_le_mul_of_nonneg_left
      ((cutoff_le P hconv v hv' hw hwc f a ha R (hg v hv')).trans
        (mul_le_mul_of_nonneg_left (hJ v hv') hR)) (norm_nonneg _)
  · rw [integral_mul_const]
    exact mul_le_of_le_one_left (mul_nonneg hR hC.le) hh

private theorem polynomial_comp (c₁ c₂ c₃ c₄ : ℝ) (n₁ n₂ n₃ n₄ : ℕ)
    (h₁ : 1 ≤ c₁) (h₂ : 1 ≤ c₂) (h₃ : 1 ≤ c₃) (h₄ : 1 ≤ c₄) :
    ∃ (c : ℝ) (n : ℕ), 1 ≤ c ∧ ∀ r : ℝ,
      c₄ * (c₃ * (c₂ * (c₁ * r ^ n₁) ^ n₂) ^ n₃) ^ n₄ = c * r ^ n := by
  refine ⟨c₄ * (c₃ * (c₂ * c₁ ^ n₂) ^ n₃) ^ n₄, n₁ * n₂ * n₃ * n₄, ?_, ?_⟩
  · exact one_le_mul_of_one_le_of_one_le h₄ (one_le_pow₀
      (one_le_mul_of_one_le_of_one_le h₃ (one_le_pow₀
        (one_le_mul_of_one_le_of_one_le h₂ (one_le_pow₀ h₁)))))
  · intro r
    simp only [mul_pow, pow_mul, mul_assoc]

set_option maxHeartbeats 1600000 in
/-- A bound for ordinary orbital integrals together with Fourier localization
and the three height estimates gives the Fourier density bound. -/
theorem orbitDensityBoundReduction : OrbitDensityBoundReductionStatement.{u} := by
  intro hHowe hO hLoc hHeight hCut hGrowth F _ _ _ _ _ G _ _ hG ψ P hc
    x hx θ hθlc hθint L hL
  have := IsModuleTopology.isTopologicalAddGroup F (Space G)
  have := t2Space_of_finiteDimensional F (Space G)
  have := locallyCompactSpace_of_finiteDimensional F (Space G)
  have := secondCountableTopology_of_finiteDimensional F (Space G)
  have := compactOpenExhaustion_of_finiteDimensional F (Space G)
  have : NonarchimedeanAddGroup (Space G) :=
    { toIsTopologicalAddGroup := inferInstance
      is_nonarchimedean := fun U hU => by
        obtain ⟨L, -, hLo, hLU⟩ := CompactOpenExhaustion.exists_subset U hU
        exact ⟨⟨L, hLo⟩, hLU⟩ }
  have : TotallySeparatedSpace (Space G) := NonarchimedeanAddGroup.instTotallySeparated
  have : TotallyDisconnectedSpace (Space G) :=
    TotallySeparatedSpace.totallyDisconnectedSpace (Space G)
  have : P.dx.IsAddHaarMeasure := (FourierProof.testFourier G ψ P).1
  have : Smooth G.X.hom := hG.smooth
  have : ConnectedSpace G.X.left := hG.connectedSpace
  obtain ⟨N, ρ, hρ⟩ := Plancherel.exists_isClosedSubgroup_fin_succ G
  obtain ⟨U₁, hU₁, hHt⟩ := hHeight G hG N ρ hρ x hx
  obtain ⟨U₂, hU₂, c₃, n₃, hc₃, hCt⟩ := hCut G hG N ρ hρ P.dg P.measures hc x hx
  obtain ⟨c₄, n₄, hc₄, hGr⟩ := hGrowth G hG N ρ hρ P.dg P.measures hc
  obtain ⟨r, hrc, hro, hLr⟩ := CompactOpenExhaustion.exists_superset L hL
  have hreg := RegularLocusProof.regularLocus G hG
  have hpatch := common_patch hHowe hO hG P hc x hx r hrc
  let U := {y | y ∈ U₁ ∧ y ∈ U₂ ∧ Regular G y ∧
    lieDiscriminantFactor F y = lieDiscriminantFactor F x ∧
    ∀ f : SchwartzBruhat (Space G), support f.val ⊆ r → P.J y (P.hat f) = P.J x (P.hat f)}
  have hU : U ∈ 𝓝 x := by
    filter_upwards [hU₁, hU₂, (hreg.2.2 x hx).2, hpatch] with y hy₁ hy₂ hy heq
    exact ⟨hy₁, hy₂, hy.1, hy.2.1, heq⟩
  obtain ⟨b, hbU, hb⟩ := unitTest P.dx hU
  obtain ⟨B, c₁, n₁, hB, hc₁, hLocal⟩ :=
    hLoc G hG ψ P (tsupport b.val) L b.hasCompactSupport.isCompact hL
  obtain ⟨c₂, n₂, hc₂, hHt'⟩ := hHt B hB
  obtain ⟨c, n, hcone, hpoly⟩ := polynomial_comp c₁ c₂ c₃ c₄ n₁ n₂ n₃ n₄ hc₁ hc₂ hc₃ hc₄
  obtain ⟨hconv, ho⟩ := hO G hG ψ P hc
  obtain ⟨a, ha⟩ := normTest (P.hat b)
  obtain ⟨C, hC, hJ⟩ := (ho a).2.2.2
  have hdx : 0 ≤ lieDiscriminantFactor F x := Real.sqrt_nonneg _
  have hcp : 0 < c := zero_lt_one.trans_le hcone
  refine ⟨1 + lieDiscriminantFactor F x * (c * C), n, by positivity, ?_⟩
  intro z hz hzreg
  let ℓ := max 1 (-Real.log (LocalField.residueNormalizedAbsoluteValue F (lieDiscriminant F z)))
  have hℓ : 1 ≤ ℓ := le_max_left _ _
  let V := {v | Regular G v ∧ v ∈ r ∧ θ v = θ z}
  have hV : V ∈ 𝓝 z := by
    filter_upwards [hreg.1.mem_nhds hzreg, hro.mem_nhds (hLr hz), hθlc z hzreg] with v hv hv' ht
    exact ⟨hv, hv', ht⟩
  obtain ⟨f, h, hf, hf1, hh, hs, hloc⟩ := hLocal z hz hzreg V hV
  have hθ : P.J x (P.hat f) = θ z := by
    rw [hθint f (fun v hv => (hf hv).1)]
    exact integrate_on_support hf1 fun v hv => (hf hv).2.2
  let R₁ := c₁ * ℓ ^ n₁
  let R₂ := c₂ * R₁ ^ n₂
  let R₃ := c₃ * R₂ ^ n₃
  have hR₁ : 1 ≤ R₁ := one_le_mul_of_one_le_of_one_le hc₁ (one_le_pow₀ hℓ)
  have hR₂ : 1 ≤ R₂ := one_le_mul_of_one_le_of_one_le hc₂ (one_le_pow₀ hR₁)
  have hR₃ : 1 ≤ R₃ := one_le_mul_of_one_le_of_one_le hc₃ (one_le_pow₀ hR₂)
  obtain ⟨w, hw, hwc, hwN, hwH, hw1⟩ := hCt R₂ hR₂
  have hθy : ∀ y ∈ support b.val,
      (lieDiscriminantFactor F x : ℂ) * (∫ g, w g * (P.hat h).val (g⁻¹ • y) ∂P.dg.val) = θ z := by
    intro y hy
    obtain ⟨hy₁, hy₂, hyr, hyd, hye⟩ := hbU hy
    obtain ⟨heq, hrad⟩ := hloc y (subset_tsupport _ hy) hyr
    have hcut := cutoff_eq P y hyr hw hwc (P.hat h) (by
      intro g hg
      obtain ⟨s, hB', hs'⟩ := hrad g hg
      obtain ⟨t, ht⟩ := hHt' R₁ hR₁ y hy₁ hyr g s hB' hs'
      exact ⟨t, hw1 y hy₂ hyr _ ht⟩)
    rw [← hyd, ← hcut, ← heq, hye f (fun v hv => (hf hv).2.1), hθ]
  have hrepr := integrate_on_support hb hθy
  simp_rw [mul_left_comm (b.val _) (lieDiscriminantFactor F x : ℂ)] at hrepr
  rw [integral_const_mul, transpose_weight P x hx hw hwc b h] at hrepr
  have hgf := hGr R₃ hR₃ (fun g => w g⁻¹) (hw.comp continuous_inv)
    (hwc.comp_homeomorph (Homeomorph.inv _)) (fun g => hwN g⁻¹)
    (fun g hg => by simpa only [rationalHeight_inv] using hwH g⁻¹ hg)
  have hR₄ := one_le_mul_of_one_le_of_one_le hc₄ (one_le_pow₀ hR₃ (n := n₄))
  have hbound := integrated_cutoff_le P hconv z h (P.hat b) a hh hs ha C hC hJ
    (hw.comp continuous_inv) (hwc.comp_homeomorph (Homeomorph.inv _))
    (c₄ * R₃ ^ n₄) (zero_le_one.trans hR₄) hgf
  change lieDiscriminantFactor F z * ‖θ z‖ ≤ _ * ℓ ^ n
  rw [← hrepr, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdx, mul_left_comm]
  apply (mul_le_mul_of_nonneg_left hbound hdx).trans
  change lieDiscriminantFactor F x * (c₄ * (c₃ * (c₂ * (c₁ * ℓ ^ n₁) ^ n₂) ^ n₃) ^ n₄ * C) ≤ _
  rw [hpoly, add_mul, one_mul]
  have hpow : 0 ≤ ℓ ^ n := pow_nonneg (zero_le_one.trans hℓ) _
  linarith only [hpow]

end Langlands.Endoscopy.LieKernel.OrbitDensityBoundReduction
