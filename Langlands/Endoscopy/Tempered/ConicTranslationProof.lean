import Langlands.Endoscopy.Tempered.ConicTranslationStatement
import Langlands.Endoscopy.Tempered.ConicSeparationProof
import Langlands.Endoscopy.Tempered.GermDilationProof
import Langlands.HarmonicAnalysis.UnitConjugation.FourierCosetTests

/-! # Transport of inverse Fourier tests of dilated lattice cosets -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open scoped _root_.Topology NNReal
open Filter MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation

universe g u
namespace ConicTranslation

/-- Small scalars take a fixed compact set into a prescribed neighborhood of zero. -/
private theorem shrink {F : Type*} [Field F] [TopologicalSpace F] {Y : Type*}
    [AddCommGroup Y] [Module F Y] [TopologicalSpace Y] [ContinuousSMul F Y]
    {L B : Set Y} (hc : IsCompact L) (hb : B ∈ 𝓝 (0 : Y)) :
    ∀ᶠ s : F in 𝓝 0, ∀ z ∈ L, s • z ∈ B := by
  obtain ⟨U, hU, hu, h0⟩ := mem_nhds_iff.mp hb
  have hs : ({0} : Set F) ×ˢ L ⊆ (fun r : F × Y => r.1 • r.2) ⁻¹' U := by
    rintro ⟨t, z⟩ ⟨ht, -⟩
    change t = 0 at ht
    change t • z ∈ U
    rwa [ht, zero_smul]
  obtain ⟨_, _, ha, -, ha0, hd, had⟩ :=
    generalized_tube_lemma isCompact_singleton hc (hu.preimage continuous_smul) hs
  filter_upwards [ha.mem_nhds (ha0 rfl)] with s hs z hz
  exact hU (had (a := (s,z)) ⟨hs, hd hz⟩)

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (ψ : UnitaryAdditiveCharacter F)
    {Y : Type} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    [TopologicalSpace Y] [IsModuleTopology F Y] [IsTopologicalAddGroup Y]
    [MeasurableSpace Y] [BorelSpace Y] {β : LinearMap.BilinForm F Y}
    (hs : β.IsSymm) (hn : β.Nondegenerate) (dY : AdditiveHaarMeasure Y)

private theorem inverse (a : Fˣ) (f : SchwartzBruhat Y) :
    let T := pairingFourierSB ψ hs hn dY
    ∃ c : ℂ, c ≠ 0 ∧ T (scalarDilation (-a) (T f)) = c • scalarDilation a⁻¹ f := by
  have := locallyCompactSpace_of_finiteDimensional F Y
  have := secondCountableTopology_of_finiteDimensional F Y
  have := compactOpenExhaustion_of_finiteDimensional F Y
  obtain ⟨C, hC, hi⟩ := exists_pos_bicharacterFourier_bicharacterFourier dY.measure
    (isSelfDualBicharacter_pairingCharacter ψ hs hn)
  let δ : ℝ≥0 := distribHaarChar F (-a) ^ Module.finrank F Y
  have hδ : δ ≠ 0 := pow_ne_zero _ distribHaarChar_pos.ne'
  refine ⟨(δ : ℝ) * (C : ℂ), mul_ne_zero (Complex.ofReal_ne_zero.mpr
    (NNReal.coe_ne_zero.mpr hδ)) (Complex.ofReal_ne_zero.mpr hC.ne'), ?_⟩
  rw [pairingFourierSB_scalarDilation]
  refine Subtype.ext (funext fun y => ?_)
  rw [Submodule.coe_smul_of_tower, Pi.smul_apply, scalarDilation_apply, inv_inv,
    NNReal.smul_def, Complex.real_smul, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
    scalarDilation_apply, inv_inv, mul_assoc]
  apply congrArg ((↑(δ : ℝ) : ℂ) * ·)
  have h : pairingFourierSB ψ hs hn dY (pairingFourierSB ψ hs hn dY f) (-a • y) =
      C * f (-(-a • y)) := hi f f.2 _
  rw [h, Units.neg_smul, neg_neg]

private theorem formula (M : AddSubgroup Y) (ho : IsOpen (M : Set Y))
    (hc : IsCompact (M : Set Y)) (x : Y) (a : Fˣ) :
    let L := (isSelfDualBicharacter_pairingCharacter ψ hs hn).annihilator (M : Set Y)
    let T := pairingFourierSB ψ hs hn dY
    ∀ y : Y, scalarDilation a (T (latticeCosetTest M ho hc x)) y =
      (L : Set Y).indicator (fun t => pairingCharacter ψ β t x * (dY.measure.real M : ℂ))
        (a⁻¹ • y) := by
  intro L T y
  exact pairingFourierSB_latticeCosetTest_apply ψ hs hn dY M ho hc x _

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [FiniteDimensional F Y]
  [IsModuleTopology F Y] [IsTopologicalAddGroup Y] [BorelSpace Y]
  [TopologicalSpace Y] [MeasurableSpace Y] in
private theorem scaled (c : Fˣ) (z x : Y) :
    pairingCharacter ψ β (c • z) x = pairingCharacter ψ β z (c • x) := by
  simp only [pairingCharacter, Units.smul_def, LinearMap.map_smul, LinearMap.smul_apply]

omit [IsTopologicalAddGroup Y] [BorelSpace Y] [MeasurableSpace Y] in
include hs hn in
private theorem phase (L : AddSubgroup Y) (a t : Fˣ) (x : Y)
    (hL : ∀ z ∈ L, t • z ∈ L)
    (d : ℂ) (φ : SchwartzBruhat Y)
    (hφ : ∀ y : Y, φ y =
      (L : Set Y).indicator (fun v => pairingCharacter ψ β v x * d) (a⁻¹ • y))
    (z u : Y) (hz : z ∈ L) (hu : u ∈ L) (hx : pairingCharacter ψ β u (t • x) = 1)
    (y : Y) :
    φ (y + (a * t) • z + (a * t) • u) = pairingCharacter ψ β z (t • x) * φ y := by
  let hB := isSelfDualBicharacter_pairingCharacter ψ hs hn
  rw [hφ, hφ, smul_add, smul_add, mul_smul, mul_smul, inv_smul_smul, inv_smul_smul]
  have hm : a⁻¹ • y + t • z + t • u ∈ (L : Set Y) ↔ a⁻¹ • y ∈ (L : Set Y) :=
    (L.add_mem_cancel_right (hL u hu)).trans (L.add_mem_cancel_right (hL z hz))
  by_cases h : a⁻¹ • y ∈ (L : Set Y)
  · rw [Set.indicator_of_mem (hm.mpr h), Set.indicator_of_mem h, hB.map_add_left,
      hB.map_add_left, scaled ψ t z, scaled ψ t u, hx, mul_one, mul_comm _ (pairingCharacter ψ β z _),
      mul_assoc]
  · rw [Set.indicator_of_notMem (mt hm.mp h), Set.indicator_of_notMem h, mul_zero]

section Transport

variable {E : Type} [TopologicalSpace E] {G : Type g} [TopologicalSpace G]
    {e : OpenPartialHomeomorph E G} {φ : SchwartzBruhat E} {b : SchwartzBruhat G}

private theorem value (hb : InChart e φ b) {j : G} (hj : j ∈ e.target) :
    b j = φ (e.symm j) := by
  simpa only [e.right_inv hj] using hb.2.2 _ (e.map_target hj)

private theorem outside (hb : InChart e φ b) {D : Set G}
    (hd : ∀ y ∈ Function.support φ, e y ∈ D) {j : G} (hj : j ∉ D) : b j = 0 := by
  by_contra hn
  have ht := hb.2.1 hn
  apply hj
  have hφ : e.symm j ∈ Function.support φ := by
    change φ (e.symm j) ≠ 0
    rwa [← value hb ht]
  simpa only [e.right_inv ht] using hd _ hφ

end Transport

end ConicTranslation
open ConicTranslation

/-- The sign in the dilation cancels the reflection in Fourier inversion.
The resulting phase detects a right translation in every conjugate chart. -/
theorem conicTranslation : ConicTranslationStatement.{g,u} := by
  intro F _ _ _ _ ψ Y _ _ _ _ _ _ _ _ β hs hn dY G _ _ _ _ _ _ Z _ _ χ p e a
    hχ hχg hβ he heq hp ha C hc hdis M W hmo hmc hwo hwc hw
  let hB := isSelfDualBicharacter_pairingCharacter ψ hs hn
  let L := hB.annihilator (M : Set Y)
  have hlo : IsOpen (L : Set Y) := hB.isOpen_annihilator hmc
  have hlc : IsCompact (L : Set Y) := hB.isCompact_annihilator_compactOpen M hmo hmc
  obtain ⟨K, hk, V, hv, hsep⟩ :=
    conicSeparation ψ hs hn dY χ p hχ hχg hβ hp C hc hdis M W hmo hmc hwo hwc
  let U := (L : Set Y) ∩ (hB.annihilator K : Set Y)
  have hu : U ∈ 𝓝 (0 : Y) := inter_mem (hlo.mem_nhds L.zero_mem)
    ((hB.isOpen_annihilator hk).mem_nhds (hB.annihilator K).zero_mem)
  obtain ⟨D, hd, B, hb, hmix⟩ := he.2.2 _ hlc U hu
  have hneg : Tendsto (fun n => ((-a n : Fˣ) : F)) atTop (𝓝 0) := by
    simpa only [Units.val_neg, neg_zero] using ha.neg
  have hsrc : e.source ∩ e ⁻¹' D ∈ 𝓝 (0 : Y) := by
    refine inter_mem (e.open_source.mem_nhds he.1) ((e.continuousAt he.1).preimage_mem_nhds ?_)
    rwa [he.2.1]
  have hsml : ∀ᶠ n in atTop, ∀ m : ℕ, ((-a n * p ^ m : Fˣ) : F) ∈ V ∩ B := by
    filter_upwards [hneg.eventually (shrink hp.isCompact_insert_range
      (inter_mem hv hb))] with n hsmall m
    rw [Units.val_mul, Units.val_pow_eq_pow_val]
    exact hsmall _ (Set.mem_insert_of_mem _ (Set.mem_range_self m))
  filter_upwards [hsml, hneg.eventually (shrink hlc hsrc)] with n hsmall hnear
  intro h x hx
  obtain ⟨m, hkx, hstable, hdir⟩ := hsep h x hx
  let φ := scalarDilation (-a n) (pairingFourierSB ψ hs hn dY (latticeCosetTest M hmo hmc x))
  have hf := formula ψ hs hn dY M hmo hmc x (-a n)
  have hsupp (y : Y) (hy : y ∈ Function.support φ) : y ∈ e.source ∩ e ⁻¹' D := by
    have hmem : (-a n)⁻¹ • y ∈ (L : Set Y) := by
      by_contra hnot
      apply hy
      exact (hf y).trans (Set.indicator_of_notMem hnot _)
    have hh : (-a n) • ((-a n)⁻¹ • y) ∈ e.source ∩ e ⁻¹' D := hnear _ hmem
    rwa [smul_inv_smul] at hh
  obtain ⟨b, hchart⟩ := GermDilation.transport e φ (fun y hy => (hsupp y hy).1)
  refine ⟨φ, b, hchart, inverse ψ hs hn dY (a n) _, ?_⟩
  intro g
  let s := -a n * p ^ m
  obtain ⟨z, hz, hwz, hr⟩ := hdir _ (hsmall m).1 g
  obtain ⟨hsz, hstep⟩ := hmix s (hsmall m).2 z hz
  let w := g⁻¹ • (s • z)
  have hgw : g • w = s • z := smul_inv_smul _ _
  have hew : g * e w * g⁻¹ = e (s • z) := by
    rw [← heq g w (hw hwz) (hgw.symm ▸ hsz), hgw]
  refine ⟨w, hwz, _, hr, ?_⟩
  intro j
  rw [hew]
  by_cases hj : j ∈ D ∨ j * e (s • z) ∈ D
  · obtain ⟨hj0, hj1, u, hU, herr⟩ := hstep j hj
    have hux : pairingCharacter ψ β u (p ^ m • x) = 1 :=
      (hB.symm _ _).trans ((hB.mem_annihilator.mp hU.2) _ hkx)
    rw [value hchart hj1, value hchart hj0, herr]
    exact phase ψ hs hn L (-a n) (p ^ m) x hstable _ φ hf z u hz hU.1 hux _
  · have hout : ∀ y ∈ Function.support φ, e y ∈ D := fun y hy => (hsupp y hy).2
    rw [outside hchart hout (not_or.mp hj).2, outside hchart hout (not_or.mp hj).1, mul_zero]

end Langlands.Endoscopy.Tempered
