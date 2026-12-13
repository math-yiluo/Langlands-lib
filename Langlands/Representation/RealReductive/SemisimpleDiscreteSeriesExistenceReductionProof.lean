import Langlands.Representation.RealReductive.CompactCartanDominantParameter
import Langlands.Representation.RealReductive.CompactCartanRhoDominance
import Langlands.Representation.RealReductive.CompactCartanSplitCenter
import Langlands.Representation.RealReductive.ConnectedInnerType
import Langlands.Representation.RealReductive.DiscreteSeriesHilbertCoefficientsProof
import Langlands.Representation.RealReductive.SemisimpleDiscreteSeriesExistenceReductionStatement

/-! # The compact Cartan criterion from parametrization and cusp forms -/

open MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

open RealReductiveGroup in
private theorem exists_regular_half_sum {𝔱 : LieSubalgebra ℝ R.lieAlgebra}
    (ht : R.IsCompactCartan 𝔱) :
    ∃ Δ, R.IsHarishChandraParameter 𝔱 (rho Δ) ∧ R.IsRegularParameter 𝔱 (rho Δ) := by
  obtain ⟨X, hX, hdom⟩ := R.exists_isDominant_positiveRootsOf ht 0
  let Δ := R.positiveRootsOf 𝔱 X
  have hΔ : R.IsPositiveSystem 𝔱 Δ := ⟨X, hX, rfl⟩
  have hpos : R.IsStrictlyDominant 𝔱 Δ (rho Δ) := by
    intro α hα
    have h := R.isStrictlyDominant_two_rho ht hΔ α hα
    simp only [rootPairing, two_nsmul, LinearMap.add_apply, Complex.add_im] at h
    unfold rootPairing
    linarith
  refine ⟨Δ, ⟨Δ, hΔ, fun α hα => (hpos α hα).le, ?_⟩, ?_⟩
  · rw [sub_self]
    exact ⟨1, continuous_const, fun X b _ => by simp⟩
  · simpa only [zero_add] using (R.regular_shift_of_isDominant ht hΔ hdom hpos).1

/-- The inverse diagonal cusp coefficient detects a compact Cartan. In the converse
direction, realization at the half sum gives an irreducible discrete series. -/
theorem semisimpleDiscreteSeriesExistenceReduction :
    SemisimpleDiscreteSeriesExistenceReductionStatement.{u, v, w} R := by
  intro hparam hcusp hmoment hconn hss hfin _ _ μ hμ
  have hi := R.isInnerType_of_connectedSpace
  have hs : R.lieSplitComponent = ⊥ := by
    refine eq_bot_iff.mpr fun X hX => ?_
    have hx := LieAlgebra.center_le_radical ℝ R.lieAlgebra (R.mem_lieSplitComponent.mp hX).2
    rw [LieAlgebra.radical_eq_bot] at hx
    exact hx
  have htop : R.zeroGroup = ⊤ := by
    refine eq_top_iff.mpr fun g _ =>
      R.connectedComponentOfOne_le_zeroGroup_of_lieSplitComponent_eq_bot hs ?_
    change g ∈ connectedComponent (1 : G)
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact Set.mem_univ _
  have hopen : IsOpen (R.zeroGroup : Set G) := by
    rw [htop, Subgroup.coe_top]
    exact isOpen_univ
  let ν := μ.comap (Subtype.val : R.zeroGroup → G)
  have hν : ν.IsHaarMeasure := Measure.IsHaarMeasure.comap (mH := inferInstance)
    (f := R.zeroGroup.subtype) μ hopen.isOpenEmbedding_subtypeVal
  have hcoeff := discreteSeriesHilbertCoefficients.{u, v, w} R inferInstance htop μ hμ
  constructor
  · rintro ⟨π, hirr, hunit, hLp⟩
    have hds := (hcoeff π hirr).mpr ⟨hunit, hLp⟩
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
    have hf := hcusp hi htop ν hν π hirr hds x hx x hx
    have hne : ⟪x, π.action (1 : G)⁻¹ x⟫_ℂ ≠ 0 := by
      rw [inv_one, map_one, one_apply_eq_self]
      exact inner_self_ne_zero.mpr hx0
    exact (hmoment hi htop _ hf hne).1
  · rintro ⟨𝔱, ht⟩
    obtain ⟨Δ, hp, hr⟩ := exists_regular_half_sum R ht
    obtain ⟨π, _, _, _, _, hirr, hds, _⟩ :=
      (hparam hconn hss hfin ν hν 𝔱 ht).2.1 _ ⟨hp, hr⟩
    exact ⟨π, hirr, (hcoeff π hirr).mp hds⟩

end Langlands.RealReductive
