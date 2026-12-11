import Langlands.Analysis.ContinuousOperatorKernel
import Langlands.Representation.RealReductive.InducedCompactPictureAction
import Langlands.Representation.RealReductive.InducedCompactPictureLeviKernel

/-! # The compact-picture action of the integrated Levi kernel -/

noncomputable section

open Function MeasureTheory MeasureTheory.Measure Set
open scoped CompactlySupported NNReal

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Langlands.RealReductive.ParabolicPair

universe u v w

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G} (P : ParabolicPair R)
  (δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual)

local notation "M₀" => P.zeroLevi.zeroGroup
local notation "S" => P.splitPartSlice
local notation "N" => P.nilradicalSubgroup
local notation "K" => R.maximalCompact
local notation "eK" => R.maximalCompactZeroGroupEquiv
local notation "eM" => P.zeroLeviZeroGroupEquiv

private theorem inducingRep_leviSliceCoordinates_apply
    (m : P.zeroLeviSubgroup) (H : S) (n : N) (x : δ.Space) :
    P.inducingRep δ ν (P.inducingSubgroupCoordinate (P.leviSliceCoordinates (m, H), n)) x =
      Complex.exp (ν H.val.toAdd + (P.rho H.val.toAdd : ℂ)) • δ.action m x := by
  let l : P.leviSubgroup := ⟨m, m.property.1⟩
  let z := l * P.splitPartExp H.val.toAdd
  have hz : P.inducingLevi
      (P.inducingSubgroupCoordinate (P.leviSliceCoordinates (m, H), n)) = z :=
    Subtype.ext (P.inducingLevi_eq z.property n.property rfl)
  have hm : P.zeroLeviPart z = m :=
    Subtype.ext (P.zeroLeviPart_mul_splitPartExp_of_mem (m := l) m.property H.val.toAdd)
  rw [P.inducingRep_apply, hz,
    P.splitCoord_mul_splitPartExp (m := l) m.property H.val.toAdd, hm]
  rfl

variable [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  [MeasurableSpace P.zeroLeviSubgroup] [BorelSpace P.zeroLeviSubgroup]
  [MeasurableSpace P.zeroLevi.zeroGroup] [BorelSpace P.zeroLevi.zeroGroup]
  [MeasurableSpace P.splitPartSlice] [BorelSpace P.splitPartSlice]
  [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup]
  (μM : Measure P.zeroLevi.zeroGroup) (μA : Measure P.splitPartSlice)
  (μN : Measure P.nilradicalSubgroup)

section Haar

variable [IsHaarMeasure μM] [IsHaarMeasure μA] [IsHaarMeasure μN]

local notation "μL" => P.leviSliceProductMeasure μM μA

/-- Fubini in split and nilradical coordinates identifies a vectorwise
Levi-slice integral with evaluation of the integrated kernel. -/
theorem integral_inducingSliceVector_eq_inducedLeviKernel
    (f : C_c(R.zeroGroup, ℂ)) (k k' : K) (x : δ.Space) :
    (∫ y : P.leviSlice × N, f ((eK k : R.zeroGroup) *
        (P.inducingSliceHomeomorph y : R.zeroGroup) * (eK k' : R.zeroGroup)⁻¹) •
        P.inducingRep δ ν (P.inducingSubgroupCoordinate y) x ∂((μL).prod μN)) =
      P.inducedLeviKernel μM μA μN δ ν f (k, k') x := by
  let := R.t2Space
  let := moduleNormedRing A
  let : T2Space A := inferInstance
  let := R.secondCountableTopology
  let := R.secondCountableTopology_zeroGroup
  let := P.zeroLevi.secondCountableTopology_zeroGroup
  let := P.zeroLevi.locallyCompactSpace_zeroGroup
  let := P.secondCountableTopology_splitPartSlice
  let := P.locallyCompactSpace_splitPartSlice
  let : SecondCountableTopology N := TopologicalSpace.Subtype.secondCountableTopology (N : Set G)
  have hN : IsClosed (N : Set G) := by
    convert P.isClosed_contractUnits.preimage R.isEmbedding.continuous using 1
    ext n
    exact P.toUnits_mem_contractUnits_iff.symm
  let : LocallyCompactSpace G := R.locallyCompactSpace
  let : LocallyCompactSpace N := hN.locallyCompactSpace
  let e : M₀ × S ≃ₜ P.leviSlice :=
    ((eM).toHomeomorph.prodCongr (Homeomorph.refl S)).trans P.leviSliceCoordinates.toHomeomorph
  let j : M₀ × (S × N) ≃ₜ P.leviSlice × N :=
    (Homeomorph.prodAssoc M₀ S N).symm.trans (e.prodCongr (Homeomorph.refl N))
  have he : MeasurePreserving e (μM.prod μA) μL := P.measurePreserving_leviSliceCoordinates μM μA
  have hj : MeasurePreserving j (μM.prod (μA.prod μN)) ((μL).prod μN) :=
    (he.prod (MeasurePreserving.id μN)).comp
      (MeasurePreserving.symm _ (measurePreserving_prodAssoc μM μA μN))
  let B (p : M₀ × (S × N)) :=
    P.inducedLeviTestCoefficient ν f k k' (eM p.1) p.2 • δ.action (eM p.1) x
  have hM : Continuous (fun p : M₀ × (S × N) => eM p.1) :=
    (eM).continuous.comp continuous_fst
  have hq : Continuous (fun p : M₀ × (S × N) => (((k, k'), eM p.1), p.2)) :=
    (continuous_const.prodMk hM).prodMk continuous_snd
  have ha : Continuous (fun p : M₀ × (S × N) => (eM p.1, x)) :=
    hM.prodMk continuous_const
  have hB : Continuous B :=
    ((P.continuous_inducedLeviTestCoefficient ν f).comp' hq).smul (δ.continuous_action.comp ha)
  obtain ⟨U, V, hU, hV, h0⟩ := P.exists_uniform_compact_inducedLeviTestCoefficient ν f
  have hBs : HasCompactSupport B := by
    apply HasCompactSupport.intro ((hU.image (eM).symm.continuous).prod hV)
    intro p hp
    have hn : eM p.1 ∉ U ∨ p.2 ∉ V :=
      (not_and_or.mp hp).imp (fun hm h => hm ⟨eM p.1, h, (eM).symm_apply_apply p.1⟩) id
    change P.inducedLeviTestCoefficient ν f k k' (eM p.1) p.2 • δ.action (eM p.1) x = 0
    rw [h0 _ _ _ _ hn, zero_smul]
  rw [← hj.integral_comp j.isClosedEmbedding.measurableEmbedding]
  calc
    _ = ∫ p, B p ∂(μM.prod (μA.prod μN)) := by
      apply integral_congr_ae
      filter_upwards with p
      have h := P.inducingRep_leviSliceCoordinates_apply δ ν (eM p.1) p.2.1 p.2.2 x
      change f ((eK k : R.zeroGroup) * (P.inducingSliceHomeomorph (j p) : R.zeroGroup) *
        (eK k' : R.zeroGroup)⁻¹) •
        P.inducingRep δ ν
          (P.inducingSubgroupCoordinate (P.leviSliceCoordinates (eM p.1, p.2.1), p.2.2)) x = B p
      rw [h, ← mul_smul]
      rfl
    _ = _ := by
      rw [integral_prod B (hB.integrable_of_hasCompactSupport hBs), P.inducedLeviKernel_apply]
      apply integral_congr_ae
      filter_upwards with m
      change (∫ y : S × N, P.inducedLeviTestCoefficient ν f k k' (eM m) y • δ.action (eM m) x
        ∂(μA.prod μN)) = _
      rw [P.inducedLeviTest_apply]
      exact integral_smul_const (P.inducedLeviTestCoefficient ν f k k' (eM m)) (δ.action (eM m) x)

/-- The integrated orbit of a smooth vector is the integral of the
operator-valued Levi kernel against its compact profile. -/
theorem exists_pos_map_and_integral_inducedLeviKernel
    (μ : Measure R.zeroGroup) [IsHaarMeasure μ] :
    ∃ c : ℝ≥0, 0 < c ∧
      μ = c • Measure.map P.inducingSliceCompactMul (((μL).prod μN).prod R.maximalCompactHaar) ∧
      ∀ (f : C_c(R.zeroGroup, ℂ)) (F : P.normalizedInductionSmooth δ ν) (k : K),
        (∫ g : R.zeroGroup, f g • F.1 ((g : G)⁻¹ * k) ∂μ) =
          (c : ℝ) • ∫ k', P.inducedLeviKernel μM μA μN δ ν f (k, k') (F.1 k')
            ∂R.maximalCompactHaar := by
  let : IsHaarMeasure μL := P.isHaarMeasure_leviSliceProductMeasure μM μA
  obtain ⟨c, hc, hμ, h⟩ := P.exists_pos_map_and_integral_inducingSliceVector δ ν μL μN μ
  refine ⟨c, hc, hμ, fun f F k => ?_⟩
  rw [h f F k]
  simp_rw [P.integral_inducingSliceVector_eq_inducedLeviKernel δ ν μM μA μN]

end Haar

/-- The integrated Levi kernel acting on the full compact-picture `L²` space. -/
def inducedLeviKernelOperator
    [IsFiniteMeasureOnCompacts μM] [IsFiniteMeasureOnCompacts μA]
    [IsFiniteMeasureOnCompacts μN] (f : C_c(R.zeroGroup, ℂ)) :
    Lp δ.Space 2 R.maximalCompactHaar →L[ℂ] Lp δ.Space 2 R.maximalCompactHaar := by
  let := R.secondCountableTopology
  let : SecondCountableTopology K :=
    TopologicalSpace.Subtype.secondCountableTopology (R.maximalCompact : Set G)
  exact Analysis.OperatorIdeals.continuousOperatorKernel R.maximalCompactHaar
    (P.inducedLeviKernel μM μA μN δ ν f)

end Langlands.RealReductive.ParabolicPair
