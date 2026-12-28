import Langlands.Endoscopy.EllipticSL2.RealProductFiniteRows
import Langlands.Global.IntegralFiniteAdeles
import Langlands.HarmonicAnalysis.RowTensorDecompositionProof
import Langlands.Representation.Hecke.TestFunction
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-! Schwartz–Bruhat tests of finite norm-one coordinates. -/

noncomputable section
open scoped QuadraticAlgebra Topology
open Langlands.Global Langlands.HarmonicAnalysis Langlands.Endoscopy.TransferFactor.ArchCentral

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
set_option autoImplicit false

variable {K : Type} [Field K] [NumberField K]
  {S : Finset (FinitePlace K)} {d : K} {W : Set (Coordinates S)}

theorem rowCoords_injective : Function.Injective (rowCoords (d := d) (W := W)) := by
  intro x y h
  exact Subtype.ext (funext fun i => Cayley.coords_injective _ (congrFun h i))

/-- Restriction of a Schwartz–Bruhat function in the ambient coordinates. -/
def finiteTest (d : K) (W : Set (Coordinates S)) (f : SchwartzBruhat (Coordinates S))
    (w : LocalRow d W) : ℂ := f (rowCoords w)

theorem finiteTest_continuous : LocalContinuous (finiteTest d W) :=
  localContinuous_of_coordinates (fun f : SchwartzBruhat (Coordinates S) => f.val)
    fun f _ => f.continuous.continuousAt

/-- A test supported inside the sampling region isolates one row in any finite family. -/
theorem finiteTest_separates (hW : IsOpen W) (s : Finset (LocalRow d W)) (w : LocalRow d W) :
    ∃ f : SchwartzBruhat (Coordinates S), Function.support f.val ⊆ W ∧
      finiteTest d W f w = 1 ∧ ∀ v ∈ s, v ≠ w → finiteTest d W f v = 0 := by
  classical
  let : ∀ v : FinitePlace K, LocallyCompactSpace (FiniteCompletion K v) := fun v =>
    (isCompact_adicCompletionIntegers K v).locallyCompactSpace_of_mem_nhds_of_addGroup
      ((Valued.isOpen_valuationSubring _).mem_nhds (v.adicCompletionIntegers K).zero_mem)
  let : ∀ v : FinitePlace K, TotallyDisconnectedSpace (FiniteCompletion K v) :=
    fun _ => inferInstance
  let B := rowCoords '' (↑(s.erase w) : Set (LocalRow d W))
  have hb : IsClosed B := ((s.erase w).finite_toSet.image rowCoords).isClosed
  have hw : rowCoords w ∈ W ∩ Bᶜ := by
    refine ⟨w.property, ?_⟩
    rintro ⟨v, hv, he⟩
    exact (Finset.mem_erase.mp hv).1 (rowCoords_injective he)
  obtain ⟨U, hc, ho, hwU, hU⟩ := exists_compact_clopen ((hW.inter hb.isOpen_compl).mem_nhds hw)
  refine ⟨Hecke.TestFunction.characteristic ho hc, ?_, ?_, ?_⟩
  · exact fun x hx => (hU (show x ∈ U from by
      by_contra hn
      exact hx (Set.indicator_of_notMem hn _))).1
  · simp [finiteTest, hwU]
  · intro v hv hne
    have hn : rowCoords v ∉ U := fun he =>
      (hU he).2 ⟨v, Finset.mem_erase.mpr ⟨hne, hv⟩, rfl⟩
    simp [finiteTest, hn]

/-- Finite distributions of point masses in the local norm-one locus. -/
def finiteDistribution (c : LocalRow d W →₀ ℂ) (f : SchwartzBruhat (Coordinates S)) : ℂ :=
  Finsupp.linearCombination ℂ (finiteTest d W f) c

theorem finiteDistribution_single (w : LocalRow d W) (a : ℂ)
    (f : SchwartzBruhat (Coordinates S)) :
    finiteDistribution (Finsupp.single w a) f = a * f (rowCoords w) := by
  rw [finiteDistribution, Finsupp.linearCombination_single, smul_eq_mul]
  rfl

theorem finiteDistribution_smul (a : ℂ) (c : LocalRow d W →₀ ℂ)
    (f : SchwartzBruhat (Coordinates S)) :
    finiteDistribution (a • c) f = a * finiteDistribution c f := by
  rw [finiteDistribution, map_smul, smul_eq_mul]
  rfl

theorem finiteDistribution_isolate {s : Finset (LocalRow d W)} (w : LocalRow d W)
    {f : SchwartzBruhat (Coordinates S)} (hf : finiteTest d W f w = 1)
    (h0 : ∀ v ∈ s, v ≠ w → finiteTest d W f v = 0)
    (c : LocalRow d W →₀ ℂ) (hc : c.support ⊆ s) : finiteDistribution c f = c w := by
  rw [finiteDistribution, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_eq_single w]
  · rw [smul_eq_mul, hf, mul_one]
  · intro v hv hn
    rw [h0 v (hc hv) hn, smul_zero]
  · intro hw
    rw [Finsupp.notMem_support_iff.mp hw, zero_smul]

theorem finiteDistribution_injective (hW : IsOpen W) :
    Function.Injective (finiteDistribution (d := d) (W := W)) := by
  classical
  intro c c' h
  ext w
  obtain ⟨f, _, hf, h0⟩ := finiteTest_separates hW (c.support ∪ c'.support) w
  rw [← finiteDistribution_isolate w hf h0 c Finset.subset_union_left,
      ← finiteDistribution_isolate w hf h0 c' Finset.subset_union_right, h]

theorem interpolate_finiteDistribution [Fact (¬ IsSquare d)] (hW : IsOpen W)
    (c : LocalRow d W →₀ ℂ) :
    Interpolates (sample (finiteTest d W)) (finiteDistribution c) :=
  (sample_iff _ finiteTest_continuous hW _).mpr fun _ => ⟨c, fun _ _ => rfl⟩

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
