import Langlands.Global.SimilitudeLocalSpecialUnitaryTraceHaar

/-! # Trace volume of deep order levels in the special unitary kernel -/

noncomputable section

open Function MeasureTheory MeasureTheory.Measure Metric Module NumberField Set Topology
open Langlands.Global Langlands.Global.RationalLattice
open Langlands.HarmonicAnalysis.UnitConjugation
open scoped Pointwise TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Langlands.Shimura.AlgebraInvolution

variable {B : Type} [Ring B] [Nontrivial B] [Algebra ℚ B] [FiniteDimensional ℚ B] [IsSimpleRing B]
  (σ : AlgebraInvolution ℚ B) (v : Langlands.Global.FinitePlace ℚ)

local notation "K" => FiniteCompletion ℚ v
local notation "A" => K ⊗[ℚ] B

private local instance (priority := high) : Algebra ℚ K :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (RingOfIntegers ℚ) ℚ v
private local instance : TopologicalSpace A := moduleTopology K A
private local instance : NontriviallyNormedField K := completionNormedField v
private local instance : NormedRing A := leftRegularNormedRing (finBasis K A)
private local instance : NormedAlgebra K A := leftRegularNormedAlgebra (finBasis K A)
private local instance : IsUltrametricDist A := leftRegularNormedRing_ultrametric (finBasis K A)
private local instance : LocallyCompactSpace K :=
  AdelicSpaceLevelTopologyProof.finiteCompletion_locallyCompactSpace ℚ v
private local instance : ProperSpace K :=
  ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K

attribute [local instance 2000] LieRing.ofAssociativeRing

local notation "τ" => AlgebraInvolution.baseChange σ K
local notation "G" => AlgebraInvolution.similitudes τ
local notation "L" => AlgebraInvolution.similitudeLieAlgebra τ
local notation "S" => AlgebraInvolution.rationalSpecialUnitaryLie σ
local notation "P" => Submodule.baseChange K S

private local instance : MeasurableSpace L := borel L
private local instance : BorelSpace L := ⟨rfl⟩
private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩
private local instance : ProperSpace P := FiniteDimensional.proper K P
private local instance : MeasurableSpace P := borel P
private local instance : BorelSpace P := ⟨rfl⟩

variable {T : Type*} [Group T] (f : (σ.baseChange (FiniteCompletion ℚ v)).similitudes →* T)

private local instance : MeasurableSpace f.ker := borel f.ker
private local instance : BorelSpace f.ker := ⟨rfl⟩

omit [Nontrivial B] [FiniteDimensional ℚ B] [IsSimpleRing B] in
/-- The points of the norm-multiplier kernel satisfying an order congruence. -/
def localKernelOrderCongruencePoints (Λ : Subring B) (a : K) : Set f.ker :=
  Subtype.val ⁻¹' (AlgebraInvolution.localOrderCongruencePoints τ (localCompletedOrder Λ v) a)

variable {r : ℝ} (hr : 0 < r) (hr₁ : r < 1)

local notation "D" => closedBall (0 : L) r
local notation "C" => AlgebraInvolution.normSimilitudeCongruence τ hr.le hr₁
local notation "J" => AlgebraInvolution.normSimilitudeKernelCongruence τ f hr hr₁
local notation "μ" => localSubspaceTraceHaar v S σ.rationalSpecialUnitaryLieTraceForm_nondegenerate

private local instance : MeasurableSpace J := borel J
private local instance : BorelSpace J := ⟨rfl⟩

omit [Nontrivial B] in
private theorem baseChange_specialUnitaryLie_le : P ≤ (L).toSubmodule := by
  intro x hx
  change x ∈ L
  have h := (σ.similitudeLieSumEquiv K (0, ⟨x, hx⟩)).property
  simpa only [SetLike.mem_coe, coe_similitudeLieSumEquiv, Submodule.coe_zero, zero_add] using h

/-- In the trace Haar normalization, sufficiently deep order congruence
sets in the norm-multiplier kernel have the mass of their special unitary Lie lattices. -/
theorem exists_measure_localKernelOrderCongruencePoints
    (e : D ≃ₜ C) (hker : ∀ x : D, f (e x).val = 1 ↔ (x.val : A) ∈ P)
    (he : ∀ x : D, ((e x).val.1.1 : A) = NormedSpace.exp (x.val : A))
    (hDist : ∀ x y, dist ((e x).val.1.1 : A) ((e y).val.1.1 : A) = dist x y)
    (Λ : Subring B) (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤) :
    ∃ δ > (0 : ℝ), ∀ (a : K), a ≠ 0 → ‖a‖ < δ →
      σ.localSpecialUnitaryTraceHaar v f hr hr₁ e hker
          (σ.localKernelOrderCongruencePoints v f Λ a) =
        localSubspaceTraceVolume v S σ.rationalSpecialUnitaryLieTraceForm_nondegenerate
          (a • (localCompletedOrder Λ v : Set A)) := by
  classical
  let O := localCompletedOrder Λ v
  let aG := σ.localSimilitudeTraceHaar v
  let aL := σ.localLieTraceHaar v
  let : aL.IsAddHaarMeasure := (σ.localLieTraceHaar_spec v).1
  let : aG.IsHaarMeasure := (σ.localSimilitudeTraceHaar_spec v).1
  let : CharZero K := Algebra.charZero_of_charZero ℚ K
  obtain ⟨b, hb⟩ := exists_order_basis_span Λ hfg hspan
  have hint (x : K) : ‖x‖ ≤ 1 ↔ x ∈ v.adicCompletionIntegers ℚ := by
    rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers]
    exact Valued.toNormedField.norm_le_one_iff
  obtain ⟨_, _, hcharts⟩ := (τ).exists_localOrderExponentialVolume
    (I := Fin (finrank ℤ Λ.toAddSubgroup.toIntSubmodule)) aL aG
  obtain ⟨η, hη, hchart⟩ := hcharts O (b.baseChange K)
    (fun x => by simpa only [hint] using mem_localCompletedOrder hb v x)
  have hO : IsCompact (O : Set A) := by
    rw [show (O : Set A) = localCoordinateLattice v (b.baseChange K) from
      Set.ext (mem_localCompletedOrder hb v)]
    exact (isCompact_isOpen_localCoordinateLattice v (b.baseChange K)).1
  obtain ⟨M, hM⟩ := hO.isBounded.exists_norm_le
  let M' := max M 1
  have hM' : 0 < M' := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨min η (r / M'), lt_min hη (div_pos hr hM'), fun a ha haδ => ?_⟩
  obtain ⟨e', he', _⟩ := hchart a ha (haδ.trans_le (min_le_left _ _))
  let U := (τ).localOrderLieLattice O a
  let W := (τ).localOrderCongruencePoints O a
  let V := σ.localKernelOrderCongruencePoints v f Λ a
  have hsmall : a • (O : Set A) ⊆ closedBall (0 : A) r := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedBall, dist_zero_right, norm_smul]
    exact (mul_le_mul_of_nonneg_left ((hM x hx).trans (le_max_left _ _)) (norm_nonneg _)).trans
      ((lt_div_iff₀ hM').mp (haδ.trans_le (min_le_right _ _))).le
  have hU : U ⊆ closedBall (0 : L) r := fun _ hx => hsmall hx
  have hmatch (x : U) : (e ⟨x.val, hU x.property⟩).val = (e' x).val := by
    apply (τ).underlyingUnit_injective (algebraMap K A).injective
    apply Units.ext
    exact (he _).trans (he' x).symm
  let hP := σ.baseChange_specialUnitaryLie_le v
  let eK := (τ).normSimilitudeKernelChart f hr hr₁ hP e hker
  let j : J → f.ker := Subtype.val
  let i : closedBall (0 : P) r → P := Subtype.val
  let X : Set P := Subtype.val ⁻¹' (a • (O : Set A))
  let Q : Set (closedBall (0 : P) r) := i ⁻¹' X
  have hJ : IsOpenEmbedding j := (J).isOpen.isOpenEmbedding_subtypeVal
  have hV : V ⊆ range j := by
    intro g hg
    let x := e'.symm ⟨g.val, hg⟩
    have h := congrArg Subtype.val (e'.apply_symm_apply ⟨g.val, hg⟩)
    have hg' := (hmatch x).trans h
    refine ⟨⟨g, ?_⟩, rfl⟩
    change g.val ∈ C
    rw [← hg']
    exact (e ⟨x.val, hU x.property⟩).property
  have hpre : (j ∘ eK) ⁻¹' V = Q := by
    ext x
    let y : D := ⟨Submodule.inclusion hP x.val, x.property⟩
    change (e y).val ∈ W ↔ (y.val : A) ∈ a • (O : Set A)
    constructor
    · intro hy
      let z := e'.symm ⟨(e y).val, hy⟩
      have h := congrArg Subtype.val (e'.apply_symm_apply ⟨(e y).val, hy⟩)
      have hz := congrArg Subtype.val (e.injective (Subtype.ext ((hmatch z).trans h)))
      rw [← hz]
      exact z.property
    · intro hy
      let z : U := ⟨y.val, hy⟩
      change (e ⟨z.val, hU z.property⟩).val ∈ W
      rw [hmatch z]
      exact (e' z).property
  have himage : j '' (eK '' Q) = V := by
    rw [← hpre, ← image_comp]
    apply image_preimage_eq_of_subset
    rwa [range_comp, eK.surjective.range_eq, image_univ]
  have hX : X ⊆ closedBall (0 : P) r := fun _ hx => hsmall hx
  have hi : MeasurableEmbedding i := MeasurableEmbedding.subtype_coe isClosed_closedBall.measurableSet
  have hQ : MeasurableSet Q := by
    have hc : IsClosed (a • (O : Set A)) := by
      rw [← Set.image_smul]
      exact (hO.image (continuous_const_smul a)).isClosed
    exact (hc.preimage continuous_subtype_val).measurableSet.preimage hi.measurable
  have heQ : MeasurableSet (eK '' Q) := eK.toMeasurableEquiv.measurableSet_image.mpr hQ
  let ν := σ.localSpecialUnitaryTraceHaar v f hr hr₁ e hker
  let : ν.IsHaarMeasure := σ.isHaarMeasure_localSpecialUnitaryTraceHaar v f hr hr₁ e hker
  let : (μ).IsAddHaarMeasure := (localSubspaceTraceHaar_spec v S _).1
  let : SecondCountableTopology K := finiteCompletion_secondCountableTopology ℚ v
  let : SecondCountableTopology A :=
    (AlgebraInvolution.coordinateEquiv K b).toHomeomorph.isEmbedding.secondCountableTopology
  let : SecondCountableTopology P := IsEmbedding.subtypeVal.secondCountableTopology
  have hν := σ.measure_localSpecialUnitaryTraceHaar v f hr hr₁ e hker
  have hcomap := (τ).comap_eq_normSimilitudeKernelHaarInChart f hr hr₁ hP e hker hDist μ ν hν
  have h := congrArg (fun m : Measure J => m (eK '' Q)) hcomap
  change (ν.comap j) (eK '' Q) = (((μ).comap i).map eK) (eK '' Q) at h
  rw [hJ.measurableEmbedding.comap_apply, himage, Measure.map_apply eK.continuous.measurable heQ,
    preimage_image_eq _ eK.injective, hi.comap_apply, show i '' Q = X from
      image_preimage_eq_of_subset (by rwa [Subtype.range_coe])] at h
  exact h

end Langlands.Shimura.AlgebraInvolution
