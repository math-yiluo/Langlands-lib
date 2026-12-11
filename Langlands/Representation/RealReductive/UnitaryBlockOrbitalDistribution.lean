import Langlands.Analysis.CompactLinearIntegralJet
import Langlands.Representation.RealReductive.UnitaryBlockOrbitalProducts

/-! # Regular block orbital derivatives as distributions -/

noncomputable section

open Filter Function Langlands.Analysis Langlands.LinearLieGroup Langlands.Shimura Matrix
  MeasureTheory Set TopologicalSpace
open scoped Classical ContDiff Distributions Matrix.Norms.Operator Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.RealReductive

variable {ι : Type*} [Fintype ι] {n : ℕ} (a : ι → Fin n → ℂ) (p : ι → ℕ)

local notation "B" => UnitaryBlockIndex a
local notation "k" b:max => unitaryDiagonalBlockRank a b
local notation "s" b:max => unitaryClusterSignature (a b.1) (p b.1) b.2
local notation "One" => (PUnit : Type)
local notation "A" => UnitaryProductBlockMatrices a
local notation "X" => UnitaryBlockAngles a
local notation "U" => AlgebraInvolution.unitary (unitaryProductBlockAdjoint a p)
local notation "eG" => unitaryProductBlockFactorEquiv a p
local notation "eA" => unitaryBlockSingletonMatrixEquiv a
local notation "eX" => unitaryBlockSingletonAngleEquiv a

private def blockAngleProjection (b : B) : X →L[ℝ] ProductMatrices One (k b) :=
  (torusAngleMap One (k b)).toContinuousLinearMap.comp
    ((ContinuousLinearMap.proj b).comp (eX).toContinuousLinearMap)

private def blockFactorConjugation (b : B) (g : U) :
    ProductMatrices One (k b) →L[ℝ] ProductMatrices One (k b) :=
  unitaryLieMatrixConjugation ((unitarySingleFactorEquiv (fun _ : One ↦ s b)).symm (eG g b))

private def blockAngleConjugation (g : U) : X →L[ℝ] A :=
  (eA).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi fun b ↦
    (blockFactorConjugation a p b g).comp (blockAngleProjection a b))

private theorem blockAngleConjugation_apply (g : U) (x : X) :
    blockAngleConjugation a p g x = (g⁻¹).val.val * unitaryBlockAngleMatrices a x * g.val.val := by
  funext i c
  let b : B := ⟨i, c⟩
  let e := unitarySingleFactorEquiv (n := k b) (fun _ : One ↦ s b)
  let u := e.symm (eG g b)
  change unitaryMatrices One (k b) (fun _ ↦ s b) u⁻¹ default *
      unitaryBlockAngleMatrices a x i c * unitaryMatrices One (k b) (fun _ ↦ s b) u default =
    (g⁻¹).val.val i c * unitaryBlockAngleMatrices a x i c * g.val.val i c
  rw [← unitarySingleFactorEquiv_matrix, ← unitarySingleFactorEquiv_matrix, map_inv,
    show e u = eG g b from e.apply_symm_apply _,
    ← show eG g⁻¹ b = (eG g b)⁻¹ from congrFun (map_inv (eG) g) b]
  rfl

private theorem continuous_blockAngleConjugation : Continuous (blockAngleConjugation a p) := by
  apply continuous_clm_apply.mpr
  intro x
  apply (eA).symm.continuous.comp
  apply continuous_pi
  intro b
  have hg : Continuous (fun g : U ↦ eG g b) :=
    (continuous_apply b).comp (eG).continuous
  have h := continuous_unitaryLieMatrixConjugation.comp
    ((unitarySingleFactorEquiv (fun _ : One ↦ s b)).symm.continuous.comp hg)
  exact h.clm_apply continuous_const

set_option maxHeartbeats 600000 in
private theorem exists_compact_blockAngleConjugation {x : X}
    (hx : unitaryBlockLinearVandermonde a x ≠ 0) (r : ℝ) :
    ∃ C : Set U, IsCompact C ∧ ∀ᶠ y in 𝓝 x, ∀ g : U,
      ‖blockAngleConjugation a p g y‖ ≤ r → g ∈ C := by
  let e (b : B) := unitarySingleFactorEquiv (n := k b) (fun _ : One ↦ s b)
  let Q (b : B) : A →L[ℝ] ProductMatrices One (k b) :=
    (ContinuousLinearMap.proj b).comp (eA).toContinuousLinearMap
  let d (b : B) (i : One) (j : Fin (k b)) : ℂ := (eX x b (i, j) : ℂ) * Complex.I
  have hregular := (unitaryBlockLinearVandermonde_ne_zero_iff a x).mp hx
  have hd (b : B) (i : One) : Injective (d b i) := fun _ _ h ↦
    hregular b i (Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h))
  choose S hS hnear using fun b : B ↦
    exists_compact_unitaryLieMatrixConjugators (p := fun _ : One ↦ s b)
      (d b) (hd b) (‖Q b‖ * r)
  let D := univ.pi (fun b ↦ e b '' S b)
  have hD : IsCompact D := isCompact_univ_pi fun b ↦ (hS b).image (e b).continuous
  refine ⟨(eG).symm '' D, hD.image (eG).symm.continuous, ?_⟩
  have hclose : ∀ᶠ y in 𝓝 x, ∀ b, ∀ u,
      ‖unitaryLieMatrixConjugation u (blockAngleProjection a b y)‖ ≤ ‖Q b‖ * r →
        u ∈ S b := by
    rw [eventually_all]
    intro b
    exact (blockAngleProjection a b).continuous.continuousAt.eventually (hnear b)
  filter_upwards [hclose] with y hy g hg
  refine ⟨eG g, fun b _ ↦ ?_, (eG).symm_apply_apply g⟩
  let u := (e b).symm (eG g b)
  refine ⟨u, hy b u ?_, (e b).apply_symm_apply _⟩
  have hQ : Q b (blockAngleConjugation a p g y) =
      unitaryLieMatrixConjugation u (blockAngleProjection a b y) := by
    change eA ((eA).symm (fun b ↦ blockFactorConjugation a p b g (blockAngleProjection a b y))) b = _
    rw [(eA).apply_symm_apply]
    rfl
  rw [← hQ]
  exact ((Q b).le_opNorm _).trans (mul_le_mul_of_nonneg_left hg (norm_nonneg _))

private local instance (b : B) : SecondCountableTopology (UnitaryBlockFactor a p b) :=
  secondCountableTopology_subgroup _

private theorem secondCountableTopology_blockUnitary : SecondCountableTopology U :=
  (eG).toHomeomorph.isEmbedding.secondCountableTopology

open private contDiff_lieVandermonde from
  Langlands.Representation.RealReductive.UnitaryLieWeightedQuadraticRadial

theorem contDiff_unitaryBlockLinearVandermonde : ContDiff ℝ ∞ (unitaryBlockLinearVandermonde a) := by
  simp_rw [show unitaryBlockLinearVandermonde a =
    (fun x ↦ ∏ b : B, unitaryLieVandermonde (eX x b)) from
      funext (unitaryBlockLinearVandermonde_eq_prod_singleton a)]
  exact contDiff_prod fun b _ ↦ contDiff_lieVandermonde.comp
    ((ContinuousLinearMap.proj b).comp (eX).toContinuousLinearMap).contDiff

variable (η : Measure (AlgebraInvolution.unitary (unitaryProductBlockAdjoint a p)))
  [IsFiniteMeasureOnCompacts η]

omit [IsFiniteMeasureOnCompacts η] in
private theorem exists_compact_unitaryBlockWeightedLieOrbital {x : X}
    (hx : unitaryBlockLinearVandermonde a x ≠ 0) (K : Compacts A) :
    ∃ C : Set U, IsCompact C ∧ ∀ F : A → ℂ, support F ⊆ K →
      unitaryBlockWeightedLieOrbital a p η F =ᶠ[𝓝 x]
        fun y ↦ unitaryBlockLinearVandermonde a y *
          ∫ g : C, F (blockAngleConjugation a p g.val y) ∂η.comap Subtype.val := by
  obtain ⟨r, hr⟩ := K.isCompact.isBounded.exists_norm_le
  obtain ⟨C, hC, hnear⟩ := exists_compact_blockAngleConjugation a p hx r
  refine ⟨C, hC, fun F hF ↦ ?_⟩
  filter_upwards [hnear] with y hy
  rw [unitaryBlockWeightedLieOrbital, unitaryBlockLieOrbitalIntegral]
  congr 1
  simp_rw [← blockAngleConjugation_apply]
  have hzero (g : U) (hg : g ∉ C) : F (blockAngleConjugation a p g y) = 0 := by
    by_contra hn
    exact hg (hy g (hr _ (hF hn)))
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero (μ := η) hzero).symm.trans
    (integral_subtype_comap hC.isClosed.measurableSet _).symm

omit [Fintype ι] in
private theorem isFiniteMeasure_comap_blockUnitary {C : Set U} (hC : IsCompact C) :
    IsFiniteMeasure (η.comap (Subtype.val : C → U)) := by
  constructor
  rw [Measure.comap_apply Subtype.val Subtype.coe_injective
    (fun _ ↦ MeasurableSet.subtype_image hC.isClosed.measurableSet) _ MeasurableSet.univ]
  simpa using hC.measure_lt_top (μ := η)

/-- At regular block angles the weighted integral of a smooth compactly
supported matrix test is smooth in the angles. -/
theorem contDiffAt_unitaryBlockWeightedLieOrbital {x : X}
    (hx : unitaryBlockLinearVandermonde a x ≠ 0)
    {F : A → ℂ} (hF : ContDiff ℝ ∞ F) (hS : HasCompactSupport F) :
    ContDiffAt ℝ ∞ (unitaryBlockWeightedLieOrbital a p η F) x := by
  let K : Compacts A := ⟨tsupport F, hS⟩
  obtain ⟨C, hC, hl⟩ := exists_compact_unitaryBlockWeightedLieOrbital a p η hx K
  let : SecondCountableTopology U := secondCountableTopology_blockUnitary a p
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let : IsFiniteMeasure (η.comap (Subtype.val : C → U)) :=
    isFiniteMeasure_comap_blockUnitary a p η hC
  have hf := contDiff_compactLinearIntegral (η.comap (Subtype.val : C → U))
    ((continuous_blockAngleConjugation a p).comp continuous_subtype_val) hF
  exact ((contDiff_unitaryBlockLinearVandermonde a).mul hf).contDiffAt.congr_of_eventuallyEq
    (hl F (subset_tsupport F))

private def unitaryBlockOrbitalJetFixedSupport {x : X}
    (hx : unitaryBlockLinearVandermonde a x ≠ 0) (K : Compacts A) {j : ℕ} (v : Fin j → X) :
    𝓓_{K}(A, ℂ) →L[ℂ] ℂ := by
  let C := (exists_compact_unitaryBlockWeightedLieOrbital a p η hx K).choose
  have hC : IsCompact C := (exists_compact_unitaryBlockWeightedLieOrbital a p η hx K).choose_spec.1
  letI : SecondCountableTopology U := secondCountableTopology_blockUnitary a p
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hC
  letI : IsFiniteMeasure (η.comap (Subtype.val : C → U)) :=
    isFiniteMeasure_comap_blockUnitary a p η hC
  exact compactLinearIntegralJet (η.comap (Subtype.val : C → U))
    ((continuous_blockAngleConjugation a p).comp continuous_subtype_val)
    K (contDiff_unitaryBlockLinearVandermonde a) x j v

private theorem unitaryBlockOrbitalJetFixedSupport_apply {x : X}
    (hx : unitaryBlockLinearVandermonde a x ≠ 0) (K : Compacts A) {j : ℕ} (v : Fin j → X)
    (F : 𝓓_{K}(A, ℂ)) :
    unitaryBlockOrbitalJetFixedSupport a p η hx K v F =
      iteratedFDeriv ℝ j (unitaryBlockWeightedLieOrbital a p η F) x v := by
  let C := (exists_compact_unitaryBlockWeightedLieOrbital a p η hx K).choose
  change iteratedFDeriv ℝ j (fun y ↦ unitaryBlockLinearVandermonde a y *
    ∫ g : C, F (blockAngleConjugation a p g.val y) ∂η.comap Subtype.val) x v = _
  have hl := (exists_compact_unitaryBlockWeightedLieOrbital a p η hx K).choose_spec.2
    F F.support_subset
  exact congrArg (fun T => T v) (hl.iteratedFDeriv ℝ j).eq_of_nhds.symm

/-- The angular jet of the regular weighted block integral, viewed as a
distribution on the whole ambient block matrix space. -/
def unitaryBlockOrbitalJet {x : X} (hx : unitaryBlockLinearVandermonde a x ≠ 0)
    {j : ℕ} (v : Fin j → X) : 𝓓((⊤ : Opens A), ℂ) →L[ℂ] ℂ :=
  TestFunction.limitCLM ℂ
    (fun F ↦ iteratedFDeriv ℝ j (unitaryBlockWeightedLieOrbital a p η F) x v)
    (fun K _ ↦ unitaryBlockOrbitalJetFixedSupport a p η hx K v)
    (fun K _ F ↦ (unitaryBlockOrbitalJetFixedSupport_apply a p η hx K v F).symm)

@[simp]
theorem unitaryBlockOrbitalJet_apply {x : X} (hx : unitaryBlockLinearVandermonde a x ≠ 0)
    {j : ℕ} (v : Fin j → X) (F : 𝓓((⊤ : Opens A), ℂ)) :
    unitaryBlockOrbitalJet a p η hx v F =
      iteratedFDeriv ℝ j (unitaryBlockWeightedLieOrbital a p η F) x v := rfl

end Langlands.RealReductive
