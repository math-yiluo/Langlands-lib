import Langlands.Representation.RealReductive.CartanDescentCompact
import Langlands.Representation.RealReductive.ParabolicLeviSliceHaar
import Langlands.Representation.RealReductive.CartanRegularCurve
import Langlands.Geometry.Manifold.LinearLieGroup.CompactMaximalTorus

/-! # Two-sided Haar measure and compact representatives for descent -/

noncomputable section

open Langlands.LinearLieGroup MeasureTheory MeasureTheory.Measure Topology

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

open private mem_zeroGroupLieAlgebra_iff from
  Langlands.Representation.RealReductive.CartanWeylSubgroup
open private mem_zeroGroupLieAlgebra_iff_mem_zeroReductive from
  Langlands.Representation.RealReductive.ParabolicLeviSliceHaar

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {h : LieSubalgebra ℝ R.lieAlgebra} {s : R.zeroGroup}

private theorem descentLie_iff
    (hH : IsClosed ((R.zeroGroupToUnits.comp (R.cartanDescentGroup s).subtype).range : Set Aˣ))
    {X : A} : X ∈ lieSubmodule _ hH ↔ X ∈ R.zeroGroupLieAlgebra ∧ Commute (R.descentVal s) X := by
  rw [mem_lieSubmodule, mem_zeroGroupLieAlgebra_iff R]
  constructor
  · intro hx
    refine ⟨fun t => ?_, commute_of_forall_commute_exp fun t => ?_⟩
    · obtain ⟨l,hl⟩ := hx t
      exact ⟨l.val,hl⟩
    · obtain ⟨l,hl⟩ := hx t
      change R.zeroGroupToUnits l.val = _ at hl
      have he := congrArg R.descentVal (R.descent_commute l.property).eq
      simp only [descentVal, map_mul, Units.val_mul, hl, coe_expUnit] at he
      exact he
  · rintro ⟨hx,hc⟩
    choose γ hγ using hx
    have hcont : Continuous γ := by
      apply R.isClosedEmbedding_zeroGroupToUnits.isEmbedding.continuous_iff.mpr
      rw [show R.zeroGroupToUnits ∘ γ = fun t : ℝ => expUnit A (t • X) from funext hγ]
      exact (continuous_expUnit A).comp (continuous_id.smul continuous_const)
    have h0 : γ 0 = 1 := by
      apply R.isClosedEmbedding_zeroGroupToUnits.injective
      apply Units.ext
      simp [hγ]
    have ht (t : ℝ) : Commute s (γ t) := by
      apply R.isClosedEmbedding_zeroGroupToUnits.injective
      apply Units.ext
      rw [map_mul, map_mul, Units.val_mul, Units.val_mul, hγ, coe_expUnit]
      exact (hc.smul_right t).exp_right.eq
    exact fun t => ⟨⟨γ t,R.mem_descent_of_path γ hcont h0 ht t⟩, hγ t⟩

/-- Right invariance on the neutral centralizer follows from dagger stability. -/
theorem isMulRightInvariant_descent (hI : R.IsInnerType)
    (ha : Commute (R.descentVal s) (R.dagger (R.descentVal s)))
    [MeasurableSpace (R.cartanDescentGroup s)] [BorelSpace (R.cartanDescentGroup s)]
    (μ : Measure (R.cartanDescentGroup s)) [IsHaarMeasure μ] : IsMulRightInvariant μ := by
  let ι := R.zeroGroupToUnits.comp (R.cartanDescentGroup s).subtype
  have hι : IsClosedEmbedding ι := R.isClosedEmbedding_zeroGroupToUnits.comp
    (R.isClosed_cartanDescentGroup s).isClosedEmbedding_subtypeVal
  let H := ι.range
  have hH : IsClosed (H : Set Aˣ) := hι.isClosed_range
  let W := lieSubmodule H hH
  let e : R.cartanDescentGroup s ≃ₜ* H := rangeHomeomorph hι
  let h : IsExpLieAlgebra H W := isExpLieAlgebra_of_isClosed H hH
  have hdag {X : A} (hX : X ∈ W) : R.dagger X ∈ W := by
    obtain ⟨hx,hc⟩ := (R.descentLie_iff hH).mp hX
    have h0 (Y : A) := mem_zeroGroupLieAlgebra_iff_mem_zeroReductive hI (X := Y)
    exact (R.descentLie_iff hH).mpr ⟨(h0 _).mpr ((R.zeroReductive hI).dagger_mem_lieAlgebra
      ((h0 _).mp hx)), R.commute_dagger_of_normal ha hc⟩
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  let : LocallyCompactSpace H := h.locallyCompactSpace
  let : SecondCountableTopology H := secondCountableTopology_subgroup H
  let η : Measure H := μ.map e
  have hη : IsHaarMeasure η := e.isHaarMeasure_map μ
  let : IsLocallyFiniteMeasure η := by
    constructor
    intro x
    obtain ⟨K, hK, hx⟩ := exists_compact_mem_nhds x
    exact ⟨K, hx, hη.toIsFiniteMeasureOnCompacts.lt_top_of_isCompact hK⟩
  have hRegular : η.Regular :=
    Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure (X := H) η
  let B := (Langlands.Algebra.regularTraceForm ℝ A).domRestrict₁₂ W W
  have hB : B.Nondegenerate := by
    apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
    intro X hX
    by_contra hn
    let Y : W := ⟨R.dagger (X : A), hdag X.property⟩
    have hzero : Langlands.Algebra.regularTrace ℝ A ((X : A) * R.dagger (X : A)) = 0 := hX Y
    have hY : (Y : A) ≠ 0 := by
      intro hz
      apply hn
      apply Subtype.ext
      change (X : A) = 0
      rw [← R.dagger.apply_apply (X : A), show R.dagger (X : A) = 0 from hz, R.dagger.apply_zero]
    have hp := R.dagger_isPositive (Y : A) hY
    change 0 < regularTrace A (R.dagger (R.dagger (X : A)) * R.dagger (X : A)) at hp
    rw [R.dagger.apply_apply] at hp
    rw [regularTrace_apply, ← Langlands.Algebra.regularTrace_apply, hzero] at hp
    exact (lt_irrefl (0 : ℝ)) hp
  have : IsMulRightInvariant η :=
    @IsExpLieAlgebra.isMulRightInvariant_of_adjointPreserves A _ _ _ _ H W h _ _ η hη hRegular B hB (by
    intro g X Y
    let a : Aˣ := g.val
    change Langlands.Algebra.regularTrace ℝ A ((h.adjoint g X : A) * (h.adjoint g Y : A)) =
      Langlands.Algebra.regularTrace ℝ A ((X : A) * (Y : A))
    rw [h.adjoint_val, h.adjoint_val]
    change Langlands.Algebra.regularTrace ℝ A (((a : A) * (X : A) * ↑a⁻¹) *
      ((a : A) * (Y : A) * ↑a⁻¹)) = _
    calc
      _ = Langlands.Algebra.regularTrace ℝ A ((a : A) * ((X : A) * (↑a⁻¹ * (a : A))) *
          (Y : A) * ↑a⁻¹) := by simp only [mul_assoc]
      _ = Langlands.Algebra.regularTrace ℝ A ((a : A) * ((X : A) * (Y : A) * ↑a⁻¹)) := by
        rw [Units.inv_mul, mul_one]
        simp only [mul_assoc]
      _ = Langlands.Algebra.regularTrace ℝ A (((X : A) * (Y : A) * ↑a⁻¹) * (a : A)) :=
        Langlands.Algebra.regularTrace_mul_comm ℝ A _ _
      _ = _ := by rw [mul_assoc ((X : A) * (Y : A)), Units.inv_mul, mul_one])
  have hmap : η.map e.symm = μ := by
    have he : Continuous (e : R.cartanDescentGroup s → H) := e.continuous
    have he' : Continuous (e.symm : H → R.cartanDescentGroup s) := e.symm.continuous
    change (μ.map e).map e.symm = μ
    rw [Measure.map_map he'.measurable he.measurable, e.symm_comp_self, Measure.map_id]
  exact hmap ▸ QuotientIntegration.isMulRightInvariant_map e.symm η

/-- The intersection with the connected centralizer is cocompact in the Cartan. -/
theorem compact_reps_cartan_descent (hR : R.IsConnectedRealPoints) (hh : R.IsThetaStableCartan h)
    (hs : s ∈ R.cartanSubgroup h) :
    ∃ B : Set (R.cartanSubgroup h), IsCompact B ∧ ∀ x : R.cartanSubgroup h,
      ∃ b ∈ B, (x : R.zeroGroup) * (b : R.zeroGroup)⁻¹ ∈ R.cartanDescentGroup s := by
  obtain ⟨e,-⟩ := R.exists_cartanSubgroupPolar hh
  let : CompactSpace (R.cartanCompactPart h) := isCompact_iff_compactSpace.mp
    (R.isCompact_cartanCompactPart h)
  let f := fun t : R.cartanCompactPart h => e (t, 0)
  have hf : Continuous f := e.continuous.comp (continuous_id.prodMk continuous_const)
  refine ⟨Set.range f, isCompact_range hf, fun x => ?_⟩
  obtain ⟨⟨t,X⟩,rfl⟩ := e.surjective x
  let γ := fun r : ℝ => e (t,r • X) * (f t)⁻¹
  have hc : Continuous γ := (e.continuous.comp
    (continuous_const.prodMk (continuous_id.smul continuous_const))).mul continuous_const
  refine ⟨f t, Set.mem_range_self t, ?_⟩
  have hm := R.mem_descent_of_path (fun r => (γ r : R.zeroGroup))
    (continuous_subtype_val.comp hc) (by simp [γ, f])
    (fun r => R.commute_of_mem_cartanSubgroup hR hh.1 hs (γ r).property) 1
  simpa only [γ, one_smul, Subgroup.coe_mul, Subgroup.coe_inv] using hm

end Langlands.RealReductive.RealReductiveGroup
