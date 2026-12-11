import Langlands.Algebra.RegularTrace
import Langlands.Geometry.Manifold.LinearLieGroup.AdjointHaar
import Langlands.Representation.RealReductive.ParabolicLeviConjugationJacobian
import Langlands.Representation.RealReductive.ZeroReductive

/-! # Two-sided Haar measure on the Levi slice -/

noncomputable section

open Langlands.LinearLieGroup MeasureTheory MeasureTheory.Measure Topology

set_option autoImplicit false

namespace Langlands.RealReductive.ParabolicPair

open private mem_zeroGroupLieAlgebra_iff from
  Langlands.Representation.RealReductive.CartanWeylSubgroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type*} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G} (P : ParabolicPair R)

private theorem mem_zeroGroupLieAlgebra_iff_mem_zeroReductive (hI : R.IsInnerType) {X : A} :
    X ∈ R.zeroGroupLieAlgebra ↔ X ∈ (R.zeroReductive hI).lieAlgebra := by
  rw [mem_zeroGroupLieAlgebra_iff R, (R.zeroReductive hI).mem_lieAlgebra]
  refine forall_congr' fun t => ?_
  exact ⟨fun ⟨z, hz⟩ => ⟨z, congrArg Units.val hz⟩, fun ⟨z, hz⟩ => ⟨z, Units.ext hz⟩⟩

private theorem dagger_mem_leviSliceRangeLie_map (hI : R.IsInnerType) {X : A}
    (hX : X ∈ P.leviSliceRangeLie.map R.zeroGroupLieAlgebra.subtype) :
    R.dagger X ∈ P.leviSliceRangeLie.map R.zeroGroupLieAlgebra.subtype := by
  obtain ⟨X₀, hX₀, rfl⟩ := hX
  have h0 (Y : A) := mem_zeroGroupLieAlgebra_iff_mem_zeroReductive hI (X := Y)
  have hZ : R.dagger (X₀ : A) ∈ R.zeroGroupLieAlgebra :=
    (h0 _).mpr ((R.zeroReductive hI).dagger_mem_lieAlgebra ((h0 _).mp X₀.property))
  have hL : (X₀ : A) ∈ P.leviGroup.lieAlgebra := hX₀
  exact ⟨⟨R.dagger (X₀ : A), hZ⟩, P.leviGroup.dagger_mem_lieAlgebra hL, rfl⟩

theorem isClosed_leviSliceRange : IsClosed (P.leviSliceRange : Set R.zeroGroupToUnits.range) := by
  convert P.isClosed_leviSlice.preimage R.zeroGroupUnitsEquiv.symm.continuous using 1
  ext x
  change x ∈ P.leviSliceRange ↔ R.zeroGroupUnitsEquiv.symm x ∈ P.leviSlice
  simpa only [R.zeroGroupUnitsEquiv.apply_symm_apply] using
    (P.zeroGroupUnitsEquiv_mem_leviSliceRange (R.zeroGroupUnitsEquiv.symm x))

/-- The realization of the Levi slice inside the ambient units. -/
def leviSliceUnitsEquiv :
    P.leviSliceRange ≃ₜ* P.leviSliceRange.map R.zeroGroupToUnits.range.subtype := by
  let H := P.leviSliceRange.map R.zeroGroupToUnits.range.subtype
  let ι := R.zeroGroupToUnits.range.subtype.comp P.leviSliceRange.subtype
  have hι : ι.range = H := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  have hclosed : IsClosed (H : Set Aˣ) :=
    R.isClosedEmbedding_zeroGroupToUnits.isClosed_range.isClosedEmbedding_subtypeVal.isClosedMap
      _ P.isClosed_leviSliceRange
  have hEmb : IsClosedEmbedding ι :=
    ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, by
      rw [← MonoidHom.coe_range, hι]
      exact hclosed⟩
  change P.leviSliceRange ≃ₜ* H
  exact hι ▸ rangeHomeomorph hEmb

/-- Left Haar measure on the Levi slice in the zero group's linear realization is
right invariant. The regular trace pairing is nondegenerate on its dagger-stable
exponential Lie algebra. -/
theorem isMulRightInvariant_leviSliceRange (hI : R.IsInnerType)
    [MeasurableSpace P.leviSliceRange] [BorelSpace P.leviSliceRange]
    (μ : Measure P.leviSliceRange) [IsHaarMeasure μ] : IsMulRightInvariant μ := by
  let W := P.leviSliceRangeLie.map R.zeroGroupLieAlgebra.subtype
  let H := P.leviSliceRange.map R.zeroGroupToUnits.range.subtype
  let e : P.leviSliceRange ≃ₜ* H := P.leviSliceUnitsEquiv
  let h : IsExpLieAlgebra H W := P.isExpLieSubgroup_leviSliceRange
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
    let Y : W := ⟨R.dagger (X : A), P.dagger_mem_leviSliceRangeLie_map hI X.property⟩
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
    have he : Continuous (e : P.leviSliceRange → H) := e.continuous
    have he' : Continuous (e.symm : H → P.leviSliceRange) := e.symm.continuous
    change (μ.map e).map e.symm = μ
    rw [Measure.map_map he'.measurable he.measurable, e.symm_comp_self, Measure.map_id]
  exact hmap ▸ QuotientIntegration.isMulRightInvariant_map e.symm η

end Langlands.RealReductive.ParabolicPair
