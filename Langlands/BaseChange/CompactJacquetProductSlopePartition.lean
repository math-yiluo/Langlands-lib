import Langlands.BaseChange.CompactJacquetProductChamber
import Langlands.BaseChange.RegularSetOpenConull
import Langlands.Representation.CuspidalSupport.FiniteBlockShapes

/-! # The regular slope partition of a product Levi -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear Geometric JacquetLanglands MeasureTheory

universe u

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private theorem ae_regularSemisimple (r : ℕ) [MeasurableSpace (GeneralLinear r F)]
    [BorelSpace (GeneralLinear r F)] (ν : Measure (GeneralLinear r F)) [ν.IsHaarMeasure] :
    ∀ᵐ g ∂ν, IsRegularSemisimple g := by
  obtain rfl : ‹MeasurableSpace (GeneralLinear r F)› = borel _ := BorelSpace.measurable_eq
  exact ae_iff.mpr ((regularSemisimpleOpenConull F r).2 ν)

variable {n : ℕ} (B : BlockShape n)
  [∀ i : Fin B.length, MeasurableSpace (GeneralLinear (B.size i) F)]
  [∀ i : Fin B.length, BorelSpace (GeneralLinear (B.size i) F)]
  (μ : ∀ i : Fin B.length, Measure (GeneralLinear (B.size i) F))
  [∀ i, (μ i).IsHaarMeasure]

/-- Product Haar measure is the sum of its restrictions to the product slope saturations. -/
def CompactJacquetProductSlopePartitionStatement
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {n : ℕ} (B : BlockShape n) [∀ i : Fin B.length, MeasurableSpace (GeneralLinear (B.size i) F)]
    [∀ i : Fin B.length, BorelSpace (GeneralLinear (B.size i) F)]
    (μ : ∀ i : Fin B.length, Measure (GeneralLinear (B.size i) F)) [∀ i, (μ i).IsHaarMeasure] : Prop :=
  Measure.pi μ = Measure.sum (fun S : BlockRefinement B =>
    (Measure.pi μ).restrict (compactJacquetProductSaturation B S))

theorem compactJacquetProductSlopePartition :
    CompactJacquetProductSlopePartitionStatement B μ := by
  classical
  let U (S : BlockRefinement B) := compactJacquetProductSaturation (F := F) B S
  have ho (S : BlockRefinement B) : IsOpen (U S) :=
    isOpen_set_pi Set.finite_univ fun i _ => isOpen_compactJacquetSlopeSaturation (S i)
  have hd : Pairwise fun S R : BlockRefinement B => Disjoint (U S) (U R) := by
    intro S R hSR
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hSR
    exact Set.disjoint_left.mpr fun x hx hy =>
      Set.disjoint_left.mp (pairwiseDisjoint_compactJacquetSlopeSaturation hi)
        (Set.mem_univ_pi.mp hx i) (Set.mem_univ_pi.mp hy i)
  have hprod : ∀ᵐ x ∂Measure.pi μ, ∀ i, IsRegularSemisimple (x i) :=
    Filter.eventually_all.2 fun i =>
      Measure.tendsto_eval_ae_ae.eventually (ae_regularSemisimple (B.size i) (μ i))
  have hcover : ∀ᵐ x ∂Measure.pi μ, x ∈ ⋃ S, U S := hprod.mono fun x hx => by
    have hex (i : Fin B.length) :
        ∃ C : BlockShape (B.size i), x i ∈ compactJacquetSlopeSaturation C := by
      apply Set.mem_iUnion.mp
      rw [(compactJacquetSlopePartition F (B.size i)).2.2]
      exact hx i
    choose S hS using hex
    exact Set.mem_iUnion.mpr ⟨S, Set.mem_univ_pi.mpr hS⟩
  calc
    Measure.pi μ = (Measure.pi μ).restrict (⋃ S, U S) :=
      (Measure.restrict_eq_self_of_ae_mem hcover).symm
    _ = _ := Measure.restrict_iUnion hd fun S => (ho S).measurableSet

end Langlands.BaseChange
