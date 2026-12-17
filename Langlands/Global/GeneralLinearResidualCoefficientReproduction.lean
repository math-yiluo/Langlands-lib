import Langlands.Global.GeneralLinearResidualCoefficientTensor
import Langlands.Automorphic.GeneralLinearCuspidalDatumAveragedSection
import Langlands.Global.AdelicBlockCompactEmbedding

/-! # Reproduction of normalized Levi slices by single-block averages -/
noncomputable section
open NumberField MeasureTheory Filter
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
namespace Langlands.Global.GeneralLinearResidual
open Automorphic Automorphic.DiscreteHeckeIsolation Langlands.CompactRepresentativeWeights
open Langlands.Analysis Langlands.FiniteVectors
open CuspidalPairPoles (IsTrivialOnSplitCentre)
open AdelicBlockParabolic AdelicBlockScalarSections AdelicBlockDeterminantCharacter
open PrimitiveAdelicHeight Automorphic.CuspidalFixedSmoothDensity
attribute [local instance] blockCompactMeasurableSpace blockCompactBorelSpace
  blockCompactSecondCountable levelGroup levelMeasurable levelBorel

variable {F : Type} [Field F] [NumberField F] {n b : ℕ}
    (d : Fin b → ℕ) (hd : ∑ i, (d i + 1) = n)
local notation "B" => cuspidalDatumShape d hd
local notation "M" => FullLevi F B
local notation "K" => standardCompact F n
local notation "Ki" j => standardInfiniteCompact F (d j + 1)
local notation "μ" j => compactProbabilityHaar (Ki j)

/-- Embed the finite adeles of one block into the full group at finite places. -/
def singleFiniteBlock (F : Type) [Field F] [NumberField F] (i : Fin b) :
    FiniteAdelicGL F (d i + 1) →ₜ* FiniteAdelicGL F n where
  toMonoidHom := ((B).leviEmbedding (FiniteAdeles F)).comp
    (MonoidHom.mulSingle (fun j => FiniteAdelicGL F (d j + 1)) i)
  continuous_toFun := ((B).leviEmbeddingContinuous (FiniteAdeles F)).continuous.comp
    (continuous_mulSingle (A := fun j => FiniteAdelicGL F (d j + 1)) i)

theorem leviEmbedding_singleFiniteBlock (i : Fin b) (l : FiniteAdelicGL F (d i + 1)) :
    (B).leviEmbedding (Adeles F) (Pi.mulSingle i (AdelicGL.ofFinite F (d i + 1) l)) =
      AdelicGL.ofFinite F n (singleFiniteBlock d hd F i l) := by
  have h : (Pi.mulSingle i (AdelicGL.ofFinite F (d i + 1) l) : M) =
      leviPair F B 1 (Pi.mulSingle i l) := by
    funext j
    by_cases e : j = i
    · subst j
      simp only [leviPair, Pi.mulSingle_eq_same, Pi.one_apply, AdelicGL.ofFinite_eq_pair]
      rfl
    · simp only [leviPair, Pi.mulSingle_eq_of_ne e, Pi.one_apply]
      rw [← AdelicGL.ofFinite_eq_pair, map_one]
  rw [h]
  exact leviEmbedding_finiteOnly B F _

variable {φ : AdelicGL F n → ℂ}

theorem normalizedSlice_continuous (hc : Continuous φ) (k : K) :
    Continuous (normalizedSlice F B φ k) := by
  have hu := Units.continuous_val.comp (leviHalfCharacter F B).continuous
  exact (hu.inv₀ fun m => Units.ne_zero _).mul
    (hc.comp ((continuous_leviEmbedding_adeles F B).mul continuous_const))

theorem exists_normalizedSlice_level (k : K) (i : Fin b)
    (hJ : ∃ J : OpenSubgroup (FiniteAdelicGL F n), ∀ (j : J) (g : AdelicGL F n),
      φ (g * AdelicGL.ofFinite F n j.val) = φ g) :
    ∃ L : OpenSubgroup (FiniteAdelicGL F (d i + 1)), CompactSpace L ∧ ∀ (l : L) (m : M),
      normalizedSlice F B φ k (m * (Pi.mulSingle i (AdelicGL.ofFinite F (d i + 1) l.val) : M)) =
        normalizedSlice F B φ k m := by
  obtain ⟨J, hJ⟩ := hJ
  let ι := singleFiniteBlock d hd F i
  let V := FiniteAdelicGL.standardIntegral F n ⊓ conjOpenSubgroup (AdelicGL.finite F n k.val) J
  obtain ⟨L, hL, hLc⟩ := OperatorRealization.exists_compact_openSubgroup_le
    (V.comap ι.toMonoidHom ι.continuous)
  refine ⟨L, isCompact_iff_compactSpace.mp hLc, fun l m => ?_⟩
  have hv : ι l.val ∈ V := hL l.property
  have ht := mem_conjOpenSubgroup hv.2
  have hh : leviHalfCharacter F B (Pi.mulSingle i (AdelicGL.ofFinite F (d i + 1) l.val)) = 1 := by
    rw [← parabolicHalfCharacter_section]
    apply parabolicHalfCharacter_eq_one_of_mem_standardCompact
    rw [(B).leviInParabolic_val, leviEmbedding_singleFiniteBlock]
    exact ofFinite_mem_standardCompact hv.1
  unfold normalizedSlice
  rw [map_mul, hh, mul_one, map_mul, leviEmbedding_singleFiniteBlock, mul_assoc,
    ofFinite_mul_eq_mul_ofFinite, ← mul_assoc, hJ ⟨_, ht⟩]

theorem exists_normalizedSlice_weight (i : Fin b) (hc : Continuous φ)
    (hK : FiniteDimensional ℂ (Submodule.span ℂ
      (Set.range fun k : K => fun g => φ (g * k.val)))) :
    ∃ w : C(Ki i, ℂ), w ∈ finiteWeights ∧ ∀ (k : K) (m : M),
      (∫ x : Ki i, w x * normalizedSlice F B φ k
        (m * blockCompactLevi F d hd (Pi.mulSingle i x)) ∂μ i) = normalizedSlice F B φ k m := by
  classical
  let V := Submodule.span ℂ (Set.range fun k : K => normalizedSlice F B φ k)
  let act := fun (m : M) (x : Ki i) => m * blockCompactLevi F d hd (Pi.mulSingle i x)
  have hstable : ∀ s ∈ V, ∀ x, (fun m => s (act m x)) ∈ V := by
    intro s hs x
    induction hs using Submodule.span_induction with
    | mem s hs =>
      obtain ⟨q, rfl⟩ := hs
      refine Submodule.subset_span ⟨⟨_, mul_mem
        (leviEmbedding_blockCompactLevi_mem F d hd (Pi.mulSingle i x)) q.property⟩, ?_⟩
      exact funext fun m => (normalizedSlice_mul_blockCompactLevi F d hd φ q _ m).symm
    | zero => exact Submodule.zero_mem _
    | add s t _ _ hs ht => exact Submodule.add_mem _ hs ht
    | smul c s _ hs => exact Submodule.smul_mem _ c hs
  have hcont : ∀ s ∈ V, ∀ m, Continuous fun x => s (act m x) := by
    intro s hs m
    induction hs using Submodule.span_induction with
    | mem s hs =>
      obtain ⟨q, rfl⟩ := hs
      exact (normalizedSlice_continuous d hd hc q).comp (continuous_const.mul
        ((continuous_blockCompactLevi F d hd).comp (continuous_mulSingle (A := fun j => ↥(Ki j)) i)))
    | zero => exact continuous_const
    | add s t _ _ hs ht => exact hs.add ht
    | smul c s _ hs => exact hs.const_smul c
  let W := (finiteWeights : StarSubalgebra ℂ C(Ki i, ℂ)).toSubmodule
  have hD : Dense (W : Set C(Ki i, ℂ)) := dense_finiteWeights (compactComplexRepresentation F _)
    continuous_compactComplexRepresentation_orbit compactComplexRepresentation_injective
  obtain ⟨w, hw, hr⟩ := Langlands.CompactWeightFiniteIdentity.compactWeightFiniteIdentity
    (μ i) 1 W act V inferInstance (fun U hU => by
      obtain ⟨a, ha⟩ := Langlands.Archimedean.CompactSmoothAverage.exists_normalized_weight (μ i) 1 hU
      exact ⟨a, hD a, ha⟩) (fun m => by simp [act])
    (finiteDimensional_span_normalizedSlice F B φ hK) hstable hcont
  exact ⟨w, hw, fun k => hr _ (Submodule.subset_span ⟨k, rfl⟩)⟩

private theorem update_mul (m : M) (i : Fin b) (y z : AdelicGL F (d i + 1)) :
    Function.update m i (y * z) = Function.update m i y * (Pi.mulSingle i z : M) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp only [Pi.mul_apply, Function.update_self, Pi.mulSingle_eq_same]
  · simp only [Pi.mul_apply, Function.update_of_ne hj, Pi.mulSingle_eq_of_ne hj, mul_one]

private theorem blockCompactLevi_single (i : Fin b) (x : Ki i) :
    blockCompactLevi F d hd (Pi.mulSingle i x) =
      Pi.mulSingle i (AdelicGL.ofInfinite F (d i + 1) x.val) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp only [blockCompactLevi_apply, Pi.mulSingle_eq_same]
  · simp only [blockCompactLevi_apply, Pi.mulSingle_eq_of_ne hj, Subgroup.coe_one, map_one]

/-- The open finite level and compact finiteness give one joint reproducing
average per block at each compact point. -/
theorem hasReproducingBlockAverages_normalizedSlice (k : K) (hc : Continuous φ)
    (hJ : ∃ J : OpenSubgroup (FiniteAdelicGL F n), ∀ (j : J) (g : AdelicGL F n),
      φ (g * AdelicGL.ofFinite F n j.val) = φ g)
    (hK : FiniteDimensional ℂ (Submodule.span ℂ
      (Set.range fun q : K => fun g => φ (g * q.val)))) :
    HasReproducingBlockAverages d hd (normalizedSlice F B φ k) := by
  intro i
  obtain ⟨L, hL, hfix⟩ := exists_normalizedSlice_level d hd k i hJ
  obtain ⟨w, hw, hrep⟩ := exists_normalizedSlice_weight d hd i hc hK
  refine ⟨L, hL, w, hw, fun m => levelCompactAverage_eq_self L w
    ((normalizedSlice_continuous d hd hc k).comp (continuous_const.update i continuous_id))
    (fun l y => ?_) (fun y => ?_)⟩
  · rw [update_mul, hfix]
  · simpa only [blockCompactLevi_single, update_mul] using hrep k (Function.update m i y)

end Langlands.Global.GeneralLinearResidual
