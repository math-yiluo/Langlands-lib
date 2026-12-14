import Langlands.Global.HermitianBoxRow

/-! # Preservation of the normalized measure by Hermitian isometries -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open MeasureTheory MeasureTheory.Measure Module Langlands.Shimura
open scoped TensorProduct NNReal

namespace Langlands.Global.WeilSiegel

section Scale

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsAddHaarMeasure] (p : G → G → Circle)

/-- A single test nonzero at the origin detects the square of the Haar
scaling factor by Fourier inversion. -/
theorem measurePreserving_of_phaseInversion (T : G ≃ₜ+ G) (hp : ∀ x y, p (T x) (T y) = p x y)
    (f : G → ℂ) (hf : f 0 ≠ 0) (hi : (∫ x, phaseFourier μ p f x ∂μ) = f 0)
    (hiT : ∀ c : ℂ, phaseFourier μ p (f ∘ T) = c • (phaseFourier μ p f ∘ T) →
      (∫ x, phaseFourier μ p (f ∘ T) x ∂μ) = (f ∘ T) 0) : MeasurePreserving T μ μ := by
  have : (μ.map T).IsAddHaarMeasure := T.isAddHaarMeasure_map μ
  obtain ⟨c, hm⟩ : ∃ c : ℝ≥0, μ.map T = c • μ := ⟨_, isAddLeftInvariant_eq_smul _ _⟩
  have he : MeasurableEmbedding T := T.toHomeomorph.isClosedEmbedding.measurableEmbedding
  have hc (g : G → ℂ) : (∫ x, g (T x) ∂μ) = (c : ℂ) * ∫ x, g x ∂μ := by
    rw [← he.integral_map, hm, integral_smul_nnreal_measure]
    rfl
  have hFT : phaseFourier μ p (f ∘ T) = (c : ℂ) • (phaseFourier μ p f ∘ T) := by
    funext y
    simpa only [phaseFourier, Function.comp_apply, Pi.smul_apply, smul_eq_mul, hp] using
      hc (fun x => f x * (p x (T y) : ℂ))
  have h := hiT c hFT
  simp only [hFT, Pi.smul_apply, smul_eq_mul, Function.comp_apply, map_zero, integral_const_mul] at h
  rw [hc (phaseFourier μ p f), hi] at h
  have hn := congrArg norm h
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg c.coe_nonneg] at hn
  have hc1 : (c : ℝ) * c = 1 := by
    apply mul_right_cancel₀ (norm_ne_zero_iff.mpr hf)
    rw [mul_assoc, hn, one_mul]
  have hc' : c = 1 := by
    apply NNReal.eq
    simp only [NNReal.coe_one]
    nlinarith [c.coe_nonneg]
  exact ⟨T.continuous.measurable, by rw [hm, hc', one_smul]⟩

end Scale

variable {d : ℕ} {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
    (b : Basis (Fin d) ℚ (B × B × B))
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
local notation "X" => (A × A × A)
local notation "Xf" => (Bf × Bf × Bf)
local notation "Z" => (X × Xf)
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : IsModuleTopology Af Bf := ⟨rfl⟩
private local instance : IsTopologicalRing Bf := IsModuleTopology.isTopologicalRing Af Bf
private local instance : MeasurableSpace Bf := borel _
private local instance : BorelSpace Bf := ⟨rfl⟩
private local instance : T2Space Af := t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ

private def finiteCoordinates : Bf ≃ₜ (Fin (finrank ℚ B) → Af) :=
  let e := ((Module.finBasis ℚ B).baseChange Af).equivFun
  ⟨e.toEquiv, IsModuleTopology.continuous_of_linearMap e.toLinearMap,
    IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap⟩

private local instance : T2Space Bf := (finiteCoordinates (B := B)).symm.t2Space
private local instance : LocallyCompactSpace Bf :=
  (finiteCoordinates (B := B)).isClosedEmbedding.locallyCompactSpace
private local instance : SecondCountableTopology Bf :=
  (finiteCoordinates (B := B)).secondCountableTopology

/-- A real linear and a finite additive automorphism acting independently. -/
def splitFrameEquiv (U : X ≃L[ℝ] X) (V : Xf ≃ₜ+ Xf) : Z ≃ₜ+ Z where
  toAddEquiv := U.toLinearEquiv.toAddEquiv.prodCongr V.toAddEquiv
  continuous_toFun := U.continuous.prodMap V.continuous
  continuous_invFun := U.symm.continuous.prodMap V.symm.continuous

/-- A compactly supported smooth real test equal to one at the origin
gives a nonvanishing test for the Haar scaling calculation. -/
theorem exists_frameBoxTest_one (L : Submodule ℤ B) :
    ∃ φ : SchwartzMap X ℂ, frameBoxTest L φ 0 = 1 := by
  obtain ⟨g, -, hg, hs, -, h0⟩ :=
    exists_contDiff_tsupport_subset (E := X) (s := Set.univ) (x := 0) (n := ⊤) Filter.univ_mem
  have hg' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hg.comp_left rfl
  let φ : SchwartzMap X ℂ := hg'.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hs)
  have hφ : φ 0 = 1 := by
    change (g 0 : ℂ) = 1
    rw [h0, Complex.ofReal_one]
  have hz := (RationalLattice.completedIntegralLattice L).zero_mem
  have hmem : (0 : Xf) ∈ frameBox L := ⟨hz, hz, hz⟩
  refine ⟨φ, ?_⟩
  rw [frameBoxTest, Set.indicator_of_mem (show (0 : Z) ∈ Prod.snd ⁻¹' frameBox L from hmem)]
  exact hφ

variable [IsSimpleRing B] (σ : AlgebraInvolution ℚ B) (a : rationalLevels σ) (ha : IsUnit (a : B))
local notation "P" => adelicFramePairing σ a
local notation "F" => phaseFourier (frameHaar b) P

include ha in
theorem integral_frameFourier (f : Z → ℂ) (hf : IsFrameRowTest b f) (hF : IsFrameRowTest b (F f)) :
    (∫ x, F f x ∂frameHaar b) = f 0 := by
  have h := hasPhasePoisson_frame b σ a ha f hf hF.2.2
  refine integral_phaseFourier_eq_zero_eval (frameHaar b) P (frameLattice B)
    (adelicFramePairing_add_right σ a) (adelicFramePairing_add_left σ a)
    (adelicFramePairing_lattice σ a) (adelicFramePairing_separating σ a ha)
    (isAddFundamentalDomain_frameDomain b) (frameHaar_frameDomain b) ?_ f hF.2.1 ?_
    (fun y => by simpa only [sub_zero] using h 0 y)
  · intro γ
    exact (continuous_subtype_val.comp ((continuous_adelicFramePairing σ a).comp
      (continuous_const.prodMk continuous_id))).measurable
  · simpa only [zero_add] using summable_frameLattice_add b f hf.2.2 0

omit [IsSimpleRing B] [Module.Finite ℚ B] in
theorem isFrameRowTest_smul (f : Z → ℂ) (hf : IsFrameRowTest b f) (z : ℂ) :
    IsFrameRowTest b (z • f) :=
  ⟨continuous_const.smul hf.1, hf.2.1.smul z, hf.2.2.smul z⟩

include ha in
theorem measurePreserving_splitFrameEquiv (U : X ≃L[ℝ] X) (V : Xf ≃ₜ+ Xf)
    (hp : ∀ x y, P (splitFrameEquiv U V x) (splitFrameEquiv U V y) = P x y)
    (f : Z → ℂ) (h0 : f 0 ≠ 0) (hc : Continuous f) (hf : IsFrameBoxDominated f)
    (hFc : Continuous (F f)) (hF : IsFrameBoxDominated (F f)) :
    MeasurePreserving (splitFrameEquiv U V) (frameHaar b) (frameHaar b) := by
  refine measurePreserving_of_phaseInversion (frameHaar b) P (splitFrameEquiv U V) hp f h0
    (integral_frameFourier b σ a ha f (isFrameRowTest_of_box b f hc hf)
      (isFrameRowTest_of_box b _ hFc hF)) ?_
  intro c he
  refine integral_frameFourier b σ a ha _ (isFrameRowTest_of_box_comp b f hc hf U V.toHomeomorph) ?_
  rw [he]
  exact isFrameRowTest_smul b _ (isFrameRowTest_of_box_comp b _ hFc hF U V.toHomeomorph) c

end Langlands.Global.WeilSiegel
