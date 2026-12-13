import Langlands.Shimura.Unitary.HarrisClozelFactoredTest
import Langlands.Shimura.Unitary.HarrisClozelRationalPlaceProduct
import Langlands.TraceFormula.AdelicHaarNormalization

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open AlgebraicGeometry MeasureTheory Topology
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.TraceFormula
open Langlands.GroupScheme Langlands.QuotientIntegration
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Shimura.HarrisClozel

variable {K : Type} [Field K] [NumberField K]
  {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {v : Place K} {I : Type} [Fintype I] {H : I → Type} [∀ i, Group (H i)]
  [∀ i, TopologicalSpace (H i)] [∀ i, IsTopologicalGroup (H i)]
  (e : PlaceGroupPoints K G v ≃ₜ* ∀ i, H i)

/-- The test at a place specified in product coordinates. -/
def primeProductTest (f : ∀ i, H i → ℂ) (y : PlaceGroupPoints K G v) : ℂ :=
  ∏ i, f i (e y i)

omit [LocallyOfFiniteType G.X.hom] in
/-- The product preserves the two finite test conditions. -/
theorem primeProductTest_regular (f : ∀ i, H i → ℂ)
    (hf : ∀ i, IsLocallyConstant (f i) ∧ HasCompactSupport (f i)) :
    IsLocallyConstant (primeProductTest e f) ∧ HasCompactSupport (primeProductTest e f) := by
  have _ : T2Space (∀ i, H i) := e.symm.toHomeomorph.isEmbedding.t2Space
  have _ : ∀ i, T2Space (H i) := t2Space_factor
  exact ⟨isLocallyConstant_chartProduct e f (fun i => (hf i).1),
    hasCompactSupport_chartProduct e f (fun i => (hf i).2)⟩

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [∀ i, IsTopologicalGroup (H i)] in
/-- Display the contribution of any one factor, even if the remaining product is empty. -/
theorem primeProductTest_eq_mul (f : ∀ i, H i → ℂ) (i : I) (y : PlaceGroupPoints K G v) :
    primeProductTest e f y = f i (e y i) * ∏ j ∈ Finset.univ.erase i, f j (e y j) :=
  (Finset.mul_prod_erase Finset.univ (fun j => f j (e y j)) (Finset.mem_univ i)).symm

variable [∀ i, MeasurableSpace (H i)] [∀ i, BorelSpace (H i)]
  (m : ∀ i, Measure (H i)) [∀ i, (m i).IsHaarMeasure]

/-- Pull the product of the chosen factor measures back to the local group. -/
def primeProductMeasure : Measure (PlaceGroupPoints K G v) :=
  Measure.map e.symm (Measure.pi m)

/-- Product measures are Haar, and right invariance on the adeles suffices for
right invariance on each factor in the chart. -/
theorem primeProductMeasure_haar_rightInvariant
    [(Measure.haar : Measure (AdelicGroupPoints K G)).IsMulRightInvariant] :
    (primeProductMeasure e m).IsHaarMeasure ∧ ∀ i, (m i).IsMulRightInvariant := by
  have _ : T2Space (∀ i, H i) := e.symm.toHomeomorph.isEmbedding.t2Space
  have _ : SecondCountableTopology (∀ i, H i) :=
    e.symm.toHomeomorph.isEmbedding.secondCountableTopology
  have _ : LocallyCompactSpace (∀ i, H i) :=
    e.symm.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  have _ : ∀ i, T2Space (H i) := t2Space_factor
  have _ : ∀ i, SecondCountableTopology (H i) := secondCountableTopology_factor
  have _ : ∀ i, LocallyCompactSpace (H i) := locallyCompactSpace_factor
  have _ : (Measure.pi m).IsHaarMeasure := Measure.pi.isHaarMeasure _
  refine ⟨e.symm.isHaarMeasure_map (Measure.pi m), ?_⟩
  let T : Finset (Place K) := {v}
  let j : T := ⟨v, Finset.mem_singleton_self v⟩
  have h := (splitProductMeasure_rightInvariant_factors K G T T.equivFin.symm
    (fun _ => Measure.haar) Measure.haar).1 (T.equivFin j)
  rw [Equiv.symm_apply_apply] at h
  have _ : (Measure.pi m).IsMulRightInvariant := isMulRightInvariant_of_continuousMulEquiv
    e.symm (Measure.haar : Measure (PlaceGroupPoints K G v)) _
  have hb : ∀ i, ∃ B : Set (H i), IsCompact B ∧ B ∈ 𝓝 1 := fun _ => exists_compact_mem_nhds _
  choose B hc hn using hb
  exact isMulRightInvariant_of_pi m B (fun i => (hc i).isClosed.measurableSet)
    (fun i => (Measure.measure_pos_of_mem_nhds (m i) (hn i)).ne') (fun i => (hc i).measure_lt_top.ne)

end Langlands.Shimura.HarrisClozel
