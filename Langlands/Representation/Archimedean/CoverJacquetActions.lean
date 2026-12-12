import Langlands.Representation.Archimedean.CoverJacquetNonvanishing
import Langlands.Representation.Archimedean.CoverIwasawa
import Langlands.Representation.RealReductive.AdmissibleCenterFinite
import Langlands.Representation.RealReductive.AlgebraicMinimalPrincipalSeriesSubrepresentationReductionProof
import Langlands.Representation.RealReductive.ParabolicEvaluation

/-! # Compact Levi and split actions on covered nilradical coinvariants -/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000

noncomputable section

open Function Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (p : E →* G) (hp : IsFiniteCentralCover p)
  (π : IrreducibleUnitaryHilbertRepresentation E (R.coverMaximalCompact p))

local notation "Kcov" => R.coverMaximalCompact p
local notation "V" => (R.coverCompactFinitePart p hp π : Type _)
local notation "D" => R.coverCompactFiniteLieAction p hp π

/-- The lifted maximal compact acts on the compact-finite smooth vectors. -/
abbrev coverCompactFiniteKAction : Representation ℂ Kcov V := by
  let := R.coverChartedSpace p hp
  let := R.lieGroup_cover p hp ∞
  exact π.compactFiniteSmoothAction 𝓘(ℝ, R.lieAlgebra)

set_option maxHeartbeats 500000 in
theorem coverCompactFiniteKAction_lie (k : Kcov) (Y : R.complexLieAlgebra) (w : V) :
    R.coverCompactFiniteKAction p hp π k (D Y w) =
      D (R.complexAdjoint (p k) Y) (R.coverCompactFiniteKAction p hp π k w) := by
  let := R.coverChartedSpace p hp
  let := R.lieGroup_cover p hp ∞
  let := R.lieGroup_cover p hp (minSmoothness ℝ 3)
  let e := R.coverEnvelopingEquiv p hp
  let z := UniversalEnvelopingAlgebra.ι ℂ Y
  have he := R.coverEnvelopingEquiv_adjoint p hp (k : E) z
  rw [show z = UniversalEnvelopingAlgebra.ι ℂ Y from rfl, R.envelopingAdjoint_ι] at he
  change π.compactFiniteSmoothAction 𝓘(ℝ, R.lieAlgebra) k
      (π.compactFiniteEnvelopingAction 𝓘(ℝ, R.lieAlgebra) (e z) w) =
    π.compactFiniteEnvelopingAction 𝓘(ℝ, R.lieAlgebra)
      (e (UniversalEnvelopingAlgebra.ι ℂ (R.complexAdjoint (p k) Y)))
      (π.compactFiniteSmoothAction 𝓘(ℝ, R.lieAlgebra) k w)
  rw [π.compactFiniteSmoothAction_enveloping 𝓘(ℝ, R.lieAlgebra), he]

variable (P : ParabolicPair R)

local notation "N" => P.nilradicalActionSpan D
local notation "Q" => R.coverJacquetModule p hp π P
local notation "s" => R.coverCompactFiniteKAction p hp π
local notation "a" => fun H => (1 : ℂ) ⊗ₜ[ℝ] P.splitLieMap H

private theorem action_mem_coverNilradicalSpan (Y : R.complexLieAlgebra) (hY : Y ∈ P.complexNilradical)
    (w : V) : D Y w ∈ N :=
  (le_iSup (fun X : P.complexNilradical => LinearMap.range (D X)) ⟨Y, hY⟩)
    (LinearMap.mem_range_self _ w)

variable (hP : P.IsMinimal)

private abbrev coverCompactLeviInclusion : P.coverM p →* R.coverMaximalCompact p :=
  Subgroup.inclusion
    (P.coverM_le_coverMaximalCompact_of_minimal p ((P.isMinimal_iff_isMinimalParabolicPair).mp hP))

local notation "iM" => coverCompactLeviInclusion R p P hP

private theorem coverCompactFiniteKAction_mem_nilradicalActionSpan (m : P.coverM p)
    (w : V) (hw : w ∈ N) : s (iM m) w ∈ N := by
  let k₀ : R.maximalCompact := ⟨p (iM m), (iM m).property⟩
  have hM : (k₀ : G) ∈ P.leviSubgroup := m.property.1
  refine (iSup_le (fun Y => ?_) : N ≤ (N).comap (s (iM m))) hw
  rintro _ ⟨v, rfl⟩
  change s (iM m) (D Y v) ∈ N
  rw [R.coverCompactFiniteKAction_lie p hp π]
  change D (R.complexAdjoint (k₀ : G) Y) (s (iM m) v) ∈ N
  rw [← pairAdjoint_eq_complexAdjoint R k₀]
  exact action_mem_coverNilradicalSpan R p hp π P _ (P.pairAdjoint_mem_complexNilradical hM Y.property) _

/-- The compact zero Levi of a minimal pair acts on the covered Jacquet module. -/
def coverJacquetCompactAction : Representation ℂ (P.coverM p) Q :=
  quotientEndHom ((s).comp iM) N (coverCompactFiniteKAction_mem_nilradicalActionSpan R p hp π P hP)

private theorem coverSplit_mem_nilradicalActionSpan (H : P.splitPart) (w : V) (hw : w ∈ N) :
    D (a H) w ∈ N := by
  refine (iSup_le (fun Y => ?_) : N ≤ (N).comap (D (a H))) hw
  rintro _ ⟨v, rfl⟩
  change D (a H) (D Y v) ∈ N
  have h : D (a H) (D Y v) = D Y (D (a H) v) + D ⁅a H, (Y : R.complexLieAlgebra)⁆ v := by
    rw [LieHom.map_lie, Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply,
      Module.End.mul_apply, add_sub_cancel]
  rw [h]
  exact (N).add_mem (action_mem_coverNilradicalSpan R p hp π P _ Y.property _)
    (action_mem_coverNilradicalSpan R p hp π P _
      (P.lie_one_tmul_splitPart_mem_complexNilradical H Y.property) _)

set_option maxHeartbeats 600000 in
/-- The split Lie algebra action on the covered Jacquet module. -/
def coverJacquetSplitAction : P.splitPart →ₗ[ℝ] Module.End ℂ Q where
  toFun H := (N).mapQ N (D (a H)) (coverSplit_mem_nilradicalActionSpan R p hp π P H)
  map_add' H H' := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun w => ?_)
    simp only [LinearMap.comp_apply, LinearMap.add_apply, Submodule.mapQ_apply, Submodule.mkQ_apply,
      map_add, TensorProduct.tmul_add, Submodule.Quotient.mk_add]
  map_smul' r H := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun w => ?_)
    have h : (1 : ℂ) ⊗ₜ[ℝ] P.splitLieMap (r • H) = (r : ℂ) • a H := by
      rw [map_smul, ← TensorProduct.smul_tmul, RCLike.real_smul_eq_coe_smul (K := ℂ),
        TensorProduct.smul_tmul']
      rfl
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, Submodule.mapQ_apply, Submodule.mkQ_apply,
      RingHom.id_apply]
    rw [h, map_smul]
    change (N).mkQ ((r : ℂ) • D (a H) w) = r • (N).mkQ (D (a H) w)
    exact (((N).mkQ).map_smul (r : ℂ) (D (a H) w)).trans
      (RCLike.real_smul_eq_coe_smul (K := ℂ) r ((N).mkQ (D (a H) w))).symm

theorem commute_coverJacquetSplitAction (H H' : P.splitPart) :
    Commute (R.coverJacquetSplitAction p hp π P H) (R.coverJacquetSplitAction p hp π P H') := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun w => ?_)
  have h := congrArg (fun T : Module.End ℂ V => T w) ((D).map_lie (a H) (a H'))
  have hzero : ⁅a H, a H'⁆ = 0 := P.lie_one_tmul_splitPart H H'
  simp only [hzero, map_zero, LinearMap.zero_apply, Ring.lie_def, LinearMap.sub_apply,
    Module.End.mul_apply] at h
  exact congrArg (N).mkQ (sub_eq_zero.mp h.symm)

theorem commute_coverJacquetSplitAction_compact (H : P.splitPart) (m : P.coverM p) :
    Commute (R.coverJacquetSplitAction p hp π P H) (R.coverJacquetCompactAction p hp π P hP m) := by
  let k₀ : R.maximalCompact := ⟨p (iM m), (iM m).property⟩
  have hM : (k₀ : G) ∈ P.leviSubgroup := m.property.1
  refine Submodule.linearMap_qext _ (LinearMap.ext fun w => ?_)
  have h := R.coverCompactFiniteKAction_lie p hp π (iM m) (a H) w
  change s (iM m) (D (a H) w) =
    D (R.complexAdjoint (k₀ : G) (a H)) (s (iM m) w) at h
  have hfix : R.pairAdjoint k₀ (a H) = a H := P.pairAdjoint_one_tmul_splitPart hM H
  rw [← pairAdjoint_eq_complexAdjoint R k₀, hfix] at h
  exact congrArg (N).mkQ h.symm

end Langlands.RealReductive.RealReductiveGroup
