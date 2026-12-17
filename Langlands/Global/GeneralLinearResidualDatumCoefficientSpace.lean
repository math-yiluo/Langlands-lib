import Langlands.Global.GeneralLinearResidualDatumLeviCoordinates
import Langlands.Global.GeneralLinearResidualCoefficientReproduction
import Langlands.Global.AdelicNormalizedLeviSliceL2

/-! # Recognition of cuspidal sections in the automorphic space -/
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
namespace Langlands.Global.GeneralLinearResidual
open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints GeneralLinearGroupPoints
open GeneralLinearStandardFamily StandardParabolicFamily AdelicBlockEisensteinGeometry
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
open Langlands.Automorphic.GroupSchemeFunctions
open AdelicBlockParabolic AdelicBlockScalarSections PrimitiveAdelicHeight
open Langlands.GeneralLinear (BlockShape)
open CuspidalPairPoles (IsTrivialOnSplitCentre)
attribute [local instance] discreteHeckeGeneralLinearIsAffine discreteHeckeGeneralLinearLocallyOfFiniteType
  cuspLeviTensorRationalGroup cuspLeviTensorContinuousGroup cuspLeviTensorSmoothGroup
  cuspLeviTensorStableGroup cuspLeviTensorFormsGroup cuspLeviTensorRealizationGroup

variable {F : Type} [Field F] [NumberField F] {n : ℕ}
local notation "G" => groupScheme (Fin n) (CommRingCat.of F)
local notation "Ad" => AdelicGroupPoints F G
local notation "eG" => adelicHomeomorph F n
local notation "K" => standardCompact F n

/-- The regularity, level, compact finiteness and radical invariance of a
standard-family automorphic function in adelic matrix coordinates. -/
theorem datumAutomorphicSpace_matrix {B : BlockShape n} {v : Ad → ℂ}
    (hv : v ∈ datumAutomorphicSpace F B) :
    let f := v ∘ (eG).symm
    (∀ b : FiniteAdelicGL F n, (fun a => f (AdelicGL.pair F n a b)) ∈
      ArchimedeanGL.smoothFunctions F n) ∧
    (∃ J : OpenSubgroup (FiniteAdelicGL F n), ∀ (j : J) (g : AdelicGL F n),
      f (g * AdelicGL.ofFinite F n j.val) = f g) ∧
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : K => fun g => f (g * k.val))) ∧
    ∀ (u : B.unipotentSubgroup (Adeles F)) (g : AdelicGL F n), f (u.val * g) = f g := by
  let f := v ∘ (eG).symm
  let ef := finiteHomeomorph F n
  let ei := infiniteHomeomorph F n
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b
    let hs := (isConnectedReductive_generalLinear F (Fin n)).smoothDimension_spec
    let u := functionInfiniteSlice F G v (ef.symm b)
    have hu := (contMDiff_iff_mem_smoothFunctions F n hs u).mp
      ((InfiniteAdelicGroupPoints.isPlotSmooth_iff_contMDiff F G hs u).mp (hv.2.1.2.1 (ef.symm b)))
    have hh : (fun a => f (AdelicGL.pair F n a b)) = fun a => u (ei.symm a) := by
      funext a
      apply congrArg v
      apply (eG).injective
      rw [ContinuousMulEquiv.apply_symm_apply, adelicHomeomorph_pair,
        ContinuousMulEquiv.apply_symm_apply, ContinuousMulEquiv.apply_symm_apply]
    exact hh.symm ▸ hu
  · obtain ⟨L, hL, hfix⟩ := hv.2.1.2.2
    refine ⟨OpenSubgroup.comap ef.symm.toMulEquiv.toMonoidHom ef.symm.continuous ⟨L, hL⟩,
      fun j g => ?_⟩
    have he : (eG).symm (AdelicGL.ofFinite F n j.val) = ofFinite F G (ef.symm j.val) := by
      apply (eG).injective
      rw [ContinuousMulEquiv.apply_symm_apply, adelicHomeomorph_ofFinite,
        ContinuousMulEquiv.apply_symm_apply]
    change v ((eG).symm (g * AdelicGL.ofFinite F n j.val)) = v ((eG).symm g)
    rw [map_mul, he]
    exact hfix _ j.property _
  · let V := Submodule.span ℂ (Set.range fun k : standardCompactPoints F n => fun g => v (g * k.val))
    let : FiniteDimensional ℂ V := finiteDimensional_compactRightTranslateSpan_of_adelicSmooth
      (standardCompactPoints_isMaximalCompact F n) hv.2.1 hv.2.2.1
    let R : (Ad → ℂ) →ₗ[ℂ] (AdelicGL F n → ℂ) := LinearMap.funLeft ℂ ℂ (eG).symm
    apply Submodule.finiteDimensional_of_le (S₂ := V.map R)
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    have hk : (eG).symm k.val ∈ standardCompactPoints F n := by
      change eG ((eG).symm k.val) ∈ K
      rw [ContinuousMulEquiv.apply_symm_apply]
      exact k.property
    refine ⟨fun g => v (g * (eG).symm k.val), Submodule.subset_span ⟨⟨_, hk⟩, rfl⟩, ?_⟩
    funext g
    exact congrArg v (map_mul (eG).symm g k.val).symm
  · intro u g
    change v ((eG).symm (u.val * g)) = v ((eG).symm g)
    rw [map_mul]
    apply hv.1 _ (Subgroup.mem_sup_left _)
    apply (mem_adelicPoints_unipotent_blockIndex_iff B _).mpr
    rw [ContinuousMulEquiv.apply_symm_apply]
    exact u.property

variable [CompactSpace (AdeleQuotient F)] {b : ℕ} (d : Fin b → ℕ) (hd : ∑ i, (d i + 1) = n)
    (S : ∀ i, CuspidalOperatorRealization F (d i))
local notation "D" => cuspidalDatumShape d hd

/-- Standard-family automorphic functions whose normalized compact slices
belong to the algebraic span of products for the given cuspidal tuple. -/
def datumCoefficientSpace : Submodule ℂ (Ad → ℂ) where
  carrier := {v | v ∈ datumAutomorphicSpace F D ∧ ∀ k : K,
    normalizedSlice F D (v ∘ (eG).symm) k ∈ blockCoefficientSpan F d hd S}
  zero_mem' := by
    refine ⟨Submodule.zero_mem _, fun k => ?_⟩
    have he : normalizedSlice F D ((0 : Ad → ℂ) ∘ (eG).symm) k = 0 := by
      funext m
      exact mul_zero _
    rw [he]
    exact Submodule.zero_mem _
  add_mem' := by
    intro v w hv hw
    refine ⟨Submodule.add_mem _ hv.1 hw.1, fun k => ?_⟩
    have he : normalizedSlice F D ((v + w) ∘ (eG).symm) k =
        normalizedSlice F D (v ∘ (eG).symm) k + normalizedSlice F D (w ∘ (eG).symm) k := by
      funext m
      exact mul_add _ _ _
    rw [he]
    exact Submodule.add_mem _ (hv.2 k) (hw.2 k)
  smul_mem' := by
    intro c v hv
    refine ⟨Submodule.smul_mem _ c hv.1, fun k => ?_⟩
    have he : normalizedSlice F D ((c • v) ∘ (eG).symm) k =
        c • normalizedSlice F D (v ∘ (eG).symm) k := by
      funext m
      exact mul_left_comm _ c _
    rw [he]
    exact Submodule.smul_mem _ c (hv.2 k)

variable {d hd S}

theorem isCuspidalDatumSection_of_mem_datumCoefficientSpace {v : Ad → ℂ}
    (hv : v ∈ datumCoefficientSpace d hd S) :
    IsCuspidalDatumSection d hd S (v ∘ (eG).symm) := by
  obtain ⟨hs, hj, hk, hu⟩ := datumAutomorphicSpace_matrix hv.1
  exact ⟨hs, hj, hk, hu, hv.2⟩

/-- For automorphic functions the compact one-block tests suffice to obtain
an algebraic product expansion of every normalized slice. -/
theorem mem_datumCoefficientSpace_of_tests {v : Ad → ℂ}
    (hS : ∀ i, IsTrivialOnSplitCentre (S i)) (hv : v ∈ datumAutomorphicSpace F D)
    (ht : ∀ k : K, HasBlockCoefficientTests d hd S (normalizedSlice F D (v ∘ (eG).symm) k)) :
    v ∈ datumCoefficientSpace d hd S := by
  obtain ⟨_, hj, hk, _⟩ := datumAutomorphicSpace_matrix hv
  refine ⟨hv, fun k => (ht k).mem_blockCoefficientSpan hS ?_⟩
  exact hasReproducingBlockAverages_normalizedSlice d hd k
    (hv.2.1.1.comp (eG).symm.continuous) hj hk

namespace DatumGramContour
variable {a : ℕ} {ha : ∑ i, (d i + 1) = a + 1} {φ : AdelicGL F (a + 1) → ℂ}
local notation "B" => cuspidalDatumShape d ha
local notation "ψ" => φ ∘ adelicHomeomorph F (a + 1)

/-- A dominated permutation integral with automorphic output has precisely
the required permuted coefficient condition. -/
theorem datumPermutationOperator_mem_datumCoefficientSpace
    (hS : ∀ i, IsTrivialOnSplitCentre (S i)) (hφ : IsCuspidalDatumSection d ha S φ)
    (w : Equiv.Perm (Fin b)) {s : Fin b → ℂ} (hdom : datumPermutationDominated F B w ψ s)
    (hv : datumPermutationOperator F B w ψ s ∈ datumAutomorphicSpace F ((B).permute w.symm)) :
    datumPermutationOperator F B w ψ s ∈
      datumCoefficientSpace (fun i => d (w.symm i)) (permutedSum d ha w) (fun i => S (w.symm i)) :=
  mem_datumCoefficientSpace_of_tests (fun i => hS (w.symm i)) hv
    (datumPermutationOperator_hasBlockCoefficientTests hS hφ w hdom)

end DatumGramContour
end Langlands.Global.GeneralLinearResidual
