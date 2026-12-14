import Langlands.Covering.KazhdanPatterson.KPTraceCoverCuspidal
import Langlands.TraceFormula.GeneralLinearRadicalIntegralVanishingProof
import Langlands.GroupScheme.Absolute.ParabolicDynamicProof
import Langlands.Global.AdelicConstantTermTransitivity

/-! # Local block averages and lifted standard radical integrals -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
universe u w
open CategoryTheory AlgebraicGeometry NumberField MeasureTheory Topology
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Global Langlands.TraceFormula Langlands.GeneralLinear
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.AdelicSubgroupPoints
open StandardParabolicFamily StandardConstantTerm

namespace Langlands.Covering.CentralCover.CoverStandardRadicalLifts

open private integral_eq_zero_of_additive_averages localBlock isClosedEmbedding_localBlock
  localBlock_mem conj_inv_mem_adelicPoints_comap from
  Langlands.TraceFormula.GeneralLinearRadicalIntegralVanishingProof

variable {F : Type u} [Field F] [NumberField F] {n : ℕ}
  {C : Type w} [Group C] [TopologicalSpace C] [IsTopologicalGroup C]

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)
private local instance : IsAffine (GLG).X.left := GroupScheme.GeneralLinear.isAffine_groupScheme _ _
private local instance : Smooth (GLG).X.hom := GroupScheme.GeneralLinear.smoothStatement _ _

/-- At one finite place every continuous homomorphic lift of each two-block group
has vanishing integrals of every two-sided translate of the test. -/
def HasZeroBlockIntegrals (π : C →* AdelicGroupPoints F GLG) (v : Langlands.Global.FinitePlace F)
    (f : C → ℂ) : Prop :=
  ∀ (a b : ℕ) (h : a + b = n), 0 < a → 0 < b →
    ∀ L : Multiplicative (Matrix (Fin a) (Fin b) (FiniteCompletion F v)) →* C, Continuous L →
    (∀ Z, GeneralLinearGroupPoints.adelicHomeomorph F n (π (L Z)) =
      AdelicGL.ofFinite F n (FiniteAdelicGL.localInclusion F n v (blockUnipotent h Z.toAdd))) →
    letI : MeasurableSpace (Matrix (Fin a) (Fin b) (FiniteCompletion F v)) := borel _
    ∀ ν : Measure (Matrix (Fin a) (Fin b) (FiniteCompletion F v)), ν.IsAddHaarMeasure →
      ∀ x y : C, ∫ Z, f (x * L (Multiplicative.ofAdd Z) * y) ∂ν = 0

/-- Vanishing at one place suffices for all proper standard radicals. -/
theorem hasZeroRadicalIntegrals_of_block {P : StandardParabolicFamily F GLG}
    {π : C →* AdelicGroupPoints F GLG} (hπ : IsFiniteCentralCovering π)
    {σ : AdelicGroupPoints.rationalSubgroup F GLG →* C}
    (j : CoverStandardRadicalLifts P π σ) {v : Langlands.Global.FinitePlace F}
    {f : C → ℂ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hlocal : HasZeroBlockIntegrals π v f) : j.HasZeroRadicalIntegrals f := by
  classical
  intro J hJ dn hdn x y
  let hG := P.connectedReductive
  have hProper : SubgroupFunctor.range (P.p J) ≠ ⊤ := by
    intro hTop
    apply hJ.ne
    apply (standardParabolicOrder F GLG hG P.T P.i P.maximalSplit P.ν P.generic).2
    exact (P.isCompatible J).parabolic_eq.symm.trans (hTop.trans
      (standardParabolicEndpoints F GLG hG P.T P.i P.maximalSplit P.ν P.generic).2.2.1.symm)
  let Q : ProperRationalParabolic GLG :=
    ⟨⟨SubgroupFunctor.range (P.p J), ⟨P.P J, P.p J, (P.isCompatible J).parabolic, rfl⟩⟩, hProper⟩
  let U := standardUnipotent P.i P.ν J.1
  have hrad : properRationalParabolicRadicals parabolicDynamic hG Q = U := by
    exact (properRationalParabolicRadicals_eq parabolicDynamic hG (P.isCompatible J).parabolic hProper
      (P.isUnipotentRadical J).isGeometricUnipotentRadical.isUnipotentRadical).trans
        (P.range_radical_eq_standardUnipotent J)
  let N := adelicPoints F GLG U
  let : IsClosed (N : Set (AdelicGroupPoints F GLG)) :=
    isClosed_adelicPoints_standardUnipotent F GLG P.i P.ν J.1
  let : CompactSpace (AdelicSubgroupPoints.RationalQuotient F GLG U) :=
    compactSpace_standardUnipotent F GLG P.i P.ν hG P.maximalSplit P.generic J.1 J.2
  let : (Measure.haar : Measure N).IsMulRightInvariant :=
    haar_isMulRightInvariant_of_compactRationalQuotient F GLG U
  obtain ⟨g, e, ⟨i, l, hil⟩, hU⟩ :=
    exists_properRationalParabolicRadicals_eq_comap parabolicDynamic hG Q
  rw [hrad] at hU
  obtain ⟨a, b, h, τ, ha, hb, hτ⟩ :=
    GroupScheme.GeneralLinear.exists_perm_thresholdWeight_eq_twoBlockWeight e (e i)
  let p := innerAdelicPoint F GLG (GroupScheme.GeneralLinear.permPoint (CommRingCat.of F) τ.symm)
  let q := innerAdelicPoint F GLG g
  let k := p * q
  let E := GeneralLinearGroupPoints.adelicHomeomorph F n
  let M := Matrix (Fin a) (Fin b) (FiniteCompletion F v)
  let embedding : Multiplicative M →* AdelicGroupPoints F GLG :=
    (E.symm.toMonoidHom).comp (localBlock F v h).toMonoidHom
  let ambient := (MulAut.conj k⁻¹).toMonoidHom.comp embedding
  have hmem (Z : Multiplicative M) : ambient Z ∈ N := by
    have hthr := GroupScheme.GeneralLinear.blockUnipotent_eq_comap_innerIso_permPoint
      (R := CommRingCat.of F) hτ
    have hw : ∀ s t, e s ≤ e t →
        GroupScheme.GeneralLinear.thresholdWeight e (e i) s ≤
          GroupScheme.GeneralLinear.thresholdWeight e (e i) t :=
      fun _ _ hst => GroupScheme.GeneralLinear.thresholdWeight_le_of_le e (e i) hst
    have ht : MulAut.conj p⁻¹ (embedding Z) ∈ adelicPoints F GLG
        (GroupScheme.GeneralLinear.blockUnipotent (Fin n) (CommRingCat.of F)
          (GroupScheme.GeneralLinear.thresholdWeight e (e i))) := by
      rw [hthr]
      exact conj_inv_mem_adelicPoints_comap _ (localBlock_mem F v h Z)
    have he := GroupScheme.GeneralLinear.blockUnipotent_le_of_le (CommRingCat.of F) hw _ ht
    change MulAut.conj (p * q)⁻¹ (embedding Z) ∈ adelicPoints F GLG U
    rw [mul_inv_rev, map_mul, MulAut.mul_apply, show U = _ from hU]
    exact conj_inv_mem_adelicPoints_comap g he
  let incl := ambient.codRestrict N hmem
  have hincl : IsClosedEmbedding incl := by
    let c := (Homeomorph.mulLeft k⁻¹).trans (Homeomorph.mulRight (k⁻¹)⁻¹)
    have hc : IsClosedEmbedding (c ∘ E.symm ∘ localBlock F v h) :=
      c.isClosedEmbedding.comp
        (E.symm.toHomeomorph.isClosedEmbedding.comp (isClosedEmbedding_localBlock F v h))
    exact IsClosedEmbedding.of_comp IsEmbedding.subtypeVal hc
  obtain ⟨z, hz⟩ := hπ.surjective k
  let L := (MulAut.conj z).toMonoidHom.comp ((j.lift J).comp incl)
  have hL : Continuous L := by
    have hc := (j.isLift J).continuous.comp hincl.continuous
    exact (continuous_const.mul hc).mul continuous_const
  have hproj (Z : Multiplicative M) : E (π (L Z)) = localBlock F v h Z := by
    change E (π (z * j.lift J (incl Z) * z⁻¹)) = _
    rw [map_mul π, map_mul π, map_inv π, hz, (j.isLift J).lift]
    change E (k * (k⁻¹ * E.symm (localBlock F v h Z) * (k⁻¹)⁻¹) * k⁻¹) = _
    simp [mul_assoc]
  let φ : N → ℂ := fun m => f (x * j.lift J m * y)
  let T := (Homeomorph.mulLeft x).trans (Homeomorph.mulRight y)
  have htrans := T.isClosedEmbedding.comp (j.isClosedEmbedding_lift hπ J)
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  have hzero : (∫ m, φ m ∂(Measure.haar : Measure N)) = 0 := by
    apply integral_eq_zero_of_additive_averages incl hincl Measure.haar φ
      (hf.comp htrans.continuous) (hfc.comp_isClosedEmbedding htrans)
    intro ν hν t
    refine (integral_congr_ae (Filter.Eventually.of_forall fun Z => ?_)).trans
      (hlocal a b h (ha.mpr ⟨l, hil⟩) (hb.mpr ⟨i, le_rfl⟩) L hL hproj ν hν
        (x * z⁻¹) (z * j.lift J t * y))
    change f (x * j.lift J (incl _ * t) * y) =
      f (x * z⁻¹ * (z * j.lift J (incl (Multiplicative.ofAdd Z)) * z⁻¹) * (z * j.lift J t * y))
    simp [map_mul, mul_assoc]
  change (∫ m, φ m ∂dn) = 0
  rw [Measure.isMulLeftInvariant_eq_smul dn Measure.haar, integral_smul_nnreal_measure,
    hzero, smul_zero]

end Langlands.Covering.CentralCover.CoverStandardRadicalLifts
