import Langlands.Algebra.RegularTrace
import Langlands.Analysis.Local.QuotientMeasureEquiv
import Langlands.Geometry.Manifold.LinearLieGroup.AdjointHaar
import Langlands.Group.GL.LeviCentralQuotientMeasure
import Langlands.Representation.Archimedean.CompactUnitaryFiniteDensity
import Langlands.Representation.Archimedean.UnitaryHilbertSquareIntegrability
import Langlands.Representation.RealReductive.AdmissibleKFiniteSmooth
import Langlands.Representation.RealReductive.CartanTraceForm
import Langlands.Representation.RealReductive.DiscreteSeriesHilbertCoefficientsBorelStatement
import Langlands.Representation.RealReductive.InductionRepresentation

/-! # The discrete-series test using Hilbert-space coefficients -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) [MeasurableSpace G] [BorelSpace G]

omit [MeasurableSpace G] [BorelSpace G] in
private theorem lieAlgebraTraceForm_nondegenerate : R.lieAlgebraTraceForm.Nondegenerate := by
  apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
  intro X hX
  by_contra hn
  have hz := hX (R.daggerLie X)
  rw [R.lieAlgebraTraceForm_apply, R.coe_daggerLie] at hz
  have hp := R.dagger_isPositive (R.dagger (X : 𝔸)) (by
    intro he
    apply hn
    apply Subtype.ext
    change (X : 𝔸) = 0
    rw [← R.dagger.apply_apply (X : 𝔸), he, R.dagger.apply_zero])
  rw [R.dagger.apply_apply, ← regularTrace_apply, hz] at hp
  exact (lt_irrefl (0 : ℝ)) hp

include R in
/-- Haar measure of a linear real reductive group is right invariant, since the
adjoint action preserves the nondegenerate trace form of the linear realization. -/
theorem RealReductiveGroup.isMulRightInvariant_of_isHaarMeasure
    (μ : Measure G) [μ.IsHaarMeasure] : μ.IsMulRightInvariant := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  have := moduleNormedRing_completeSpace 𝔸
  let : MeasurableSpace R.toUnits.range := borel R.toUnits.range
  have : BorelSpace R.toUnits.range := ⟨rfl⟩
  let e := R.rangeEquiv
  let ν := μ.map e
  have : LocallyCompactSpace R.toUnits.range := R.isExpLieAlgebra.locallyCompactSpace
  have : SecondCountableTopology R.toUnits.range :=
    Langlands.LinearLieGroup.secondCountableTopology_subgroup _
  have : ν.IsHaarMeasure := e.isHaarMeasure_map μ
  have : ν.IsMulRightInvariant := by
    refine R.isExpLieAlgebra.isMulRightInvariant_of_adjointPreserves ν _
      (lieAlgebraTraceForm_nondegenerate R) fun g X Y => ?_
    simp only [R.lieAlgebraTraceForm_apply, Langlands.LinearLieGroup.IsExpLieAlgebra.adjoint_val]
    let a : 𝔸ˣ := g.val
    change regularTrace 𝔸 (((a : 𝔸) * (X : 𝔸) * (↑a⁻¹ : 𝔸)) *
      ((a : 𝔸) * (Y : 𝔸) * (↑a⁻¹ : 𝔸))) = regularTrace 𝔸 ((X : 𝔸) * (Y : 𝔸))
    calc
      _ = regularTrace 𝔸 ((a : 𝔸) * ((X : 𝔸) * ((↑a⁻¹ : 𝔸) * (a : 𝔸))) *
          (Y : 𝔸) * (↑a⁻¹ : 𝔸)) := by simp only [mul_assoc]
      _ = regularTrace 𝔸 ((a : 𝔸) * ((X : 𝔸) * (Y : 𝔸) * (↑a⁻¹ : 𝔸))) := by
        rw [Units.inv_mul, mul_one]
        simp only [mul_assoc]
      _ = regularTrace 𝔸 (((X : 𝔸) * (Y : 𝔸) * (↑a⁻¹ : 𝔸)) * (a : 𝔸)) := by
        simpa only [regularTrace_apply, Langlands.Algebra.regularTrace_apply] using
          Langlands.Algebra.regularTrace_mul_comm ℝ 𝔸 (a : 𝔸)
            ((X : 𝔸) * (Y : 𝔸) * (↑a⁻¹ : 𝔸))
      _ = _ := by rw [mul_assoc ((X : 𝔸) * (Y : 𝔸)), Units.inv_mul, mul_one]
  have hmap : ν.map e.symm = μ := by
    have he : Continuous (e : G → R.toUnits.range) := e.continuous
    have he' : Continuous (e.symm : R.toUnits.range → G) := e.symm.continuous
    change (μ.map e).map e.symm = μ
    rw [Measure.map_map he'.measurable he.measurable, e.symm_comp_self, Measure.map_id]
  exact hmap ▸ Langlands.QuotientIntegration.isMulRightInvariant_map e.symm ν

variable [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]

omit [BorelSpace G] in
/-- The \(K\)-finite discrete-series test and the Hilbert-space coefficient test
agree for unitary irreducibles on a Borel group equal to its norm-one subgroup. -/
theorem discreteSeriesHilbertCoefficients :
    DiscreteSeriesHilbertCoefficientsBorelStatement.{u, v, w} R := by
  intro hBorel htop μ hμ π hirr
  let : BorelSpace G := hBorel
  let ν := μ.comap (Subtype.val : R.zeroGroup → G)
  have hopen : IsOpen (R.zeroGroup : Set G) := by
    rw [htop, Subgroup.coe_top]
    exact isOpen_univ
  have hmeas : MeasurableEmbedding (Subtype.val : R.zeroGroup → G) :=
    hopen.isOpenEmbedding_subtypeVal.measurableEmbedding
  have hmap : ν.map Subtype.val = μ := by
    change (μ.comap (Subtype.val : R.zeroGroup → G)).map Subtype.val = μ
    rw [hmeas.map_comap, Subtype.range_coe, htop, Subgroup.coe_top, Measure.restrict_univ]
  have hcoeff (x y : π.Space) :
      MemLp (fun h : R.zeroGroup => ⟪x, π.action (h : G) y⟫_ℂ) 2 ν ↔
        MemLp (fun g : G => ⟪x, π.action g y⟫_ℂ) 2 μ := by
    change MemLp ((fun g : G => ⟪x, π.action g y⟫_ℂ) ∘ Subtype.val) 2 ν ↔
      MemLp (fun g : G => ⟪x, π.action g y⟫_ℂ) 2 μ
    rw [← hmeas.memLp_map_measure_iff, hmap]
  constructor
  · intro h
    have hunit : π.IsUnitary := fun g x y =>
      h.1 ⟨g, htop ▸ Subgroup.mem_top g⟩ x y
    refine ⟨hunit, ?_⟩
    have : Nontrivial π.Space := hirr.1
    let W := Langlands.Archimedean.kFiniteVectors
      (Langlands.Archimedean.linearRepresentation π.action) R.maximalCompact
    have hd : Dense (W : Set π.Space) :=
      Langlands.Archimedean.dense_finiteVectors_of_compactUnitary
        R.maximalCompactHaar (π.action.comp R.maximalCompact.subtype)
        (π.continuous_action.comp (continuous_subtype_val.prodMap continuous_id))
        (fun k => hunit (k : G))
    obtain ⟨x, hx, hx0⟩ := hd.exists_mem_open (U := {x : π.Space | x ≠ 0})
      (isOpen_ne_fun continuous_id continuous_const) (exists_ne (0 : π.Space))
    have : T2Space G := t2Space_group R
    have : LocallyCompactSpace G := R.locallyCompactSpace
    have : SecondCountableTopology G := R.secondCountableTopology
    have : μ.IsHaarMeasure := hμ
    have : μ.IsMulRightInvariant := R.isMulRightInvariant_of_isHaarMeasure μ
    have : μ.IsInvInvariant := Langlands.isInvInvariant_of_isMulRightInvariant μ
    exact Langlands.Archimedean.memLp_two_coefficients_of_one π.action μ π.continuous_action
      hunit hirr hx0 hx0 ((hcoeff x x).mp (h.2 x hx x hx))
  · rintro ⟨hunit, hall⟩
    exact ⟨fun g => hunit (g : G), fun x _ y _ => (hcoeff x y).mpr (hall x y)⟩

end Langlands.RealReductive
