import Langlands.Endoscopy.SimultaneousTransfer.ClassChart
import Mathlib.Topology.InductiveDimension.Classes

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme HarmonicAnalysis
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u w z
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

namespace LocalMatching
variable {X : SourceSpace F} {Y : StableSpace F} (A : LocalMatching X Y)

theorem row_congr (p : A.N.rows Y.E) (f g : X.tests.Test)
    (h : ∀ i : Regular X.α, i.val ∈ A.N.locus Y.E p.val →
      X.tests.orbital i f = X.tests.orbital i g) : A.rows.row p f = A.rows.row p g := by
  let R := NormData.consistent (A.reps p)
  let o := fun i : Regular X.α => X.tests.orbital i
  change Finsupp.linearCombination ℂ o (A.A.coeff p.val R) f =
    Finsupp.linearCombination ℂ o (A.A.coeff p.val R) g
  simp only [Factors.coeff, map_sum, LinearMap.sum_apply, Finsupp.linearCombination_single,
    LinearMap.smul_apply]
  apply Finset.sum_congr rfl
  intro i hi
  unfold o
  rw [h i (R.classes.mem ⟨i, hi⟩)]

theorem row_zero (p : A.N.rows Y.E) (f : X.tests.Test)
    (h : ∀ i : Regular X.α, i.val ∈ A.N.locus Y.E p.val → X.tests.orbital i f = 0) :
    A.rows.row p f = 0 := by
  rw [A.row_congr p f 0 (fun i hi => (h i hi).trans (map_zero _).symm), map_zero]

end LocalMatching

namespace LocalFamily.ClassChart
variable {Z : LocalFamily.{u,w} F} {T : Type z} [TopologicalSpace T] (C : Z.ClassChart T)

def pull {V : Set T} (hV : IsClopen V) : OrbitCut (rationalTwist Z.X.α) where
  carrier := C.source ⁻¹' V
  clopen := hV.preimage C.continuous
  saturated := by intro g x; simp only [Set.mem_preimage, C.invariant]

variable [CharZero F] (laws : DescentLaws.{u})

theorem row_pull {V : Set T} (hV : IsClopen V) (j : (Z.diagram laws).Regular (Z.rows laws))
    (f : SchwartzBruhat (rationalPoints Z.X.G)) [Decidable (C.value laws j ∈ V)] :
    (Z.diagram laws).regularRow (Z.rows laws) j ((C.pull hV).cut f) =
      if C.value laws j ∈ V then (Z.diagram laws).regularRow (Z.rows laws) j f else 0 := by
  classical
  split
  · next hj =>
    apply (Z.main j.1).row_congr j.2
    intro i hi
    have he : C.source i.val = C.value laws j := (C.matching j.1 j.2 i hi).1
    exact ((C.pull hV).normalized Z.X.d i f).trans (ite_eq_left (show C.source i.val ∈ V by rwa [he]))
  · next hj =>
    apply (Z.main j.1).row_zero j.2
    intro i hi
    have he : C.source i.val = C.value laws j := (C.matching j.1 j.2 i hi).1
    exact ((C.pull hV).normalized Z.X.d i f).trans (ite_eq_right (show C.source i.val ∉ V by rwa [he]))

variable (coh : Z.X.D.Coherent) (disc : DiscriminantConjugacyStatement.{u})

include coh disc in
theorem row_lands (f : Z.X.tests.Test) (hf : Z.X.tests.classOf f ∈ (Z.diagram laws).cuspidal)
    (j : (Z.diagram laws).Regular (Z.rows laws))
    (hj : (Z.diagram laws).regularRow (Z.rows laws) j f ≠ 0) : C.value laws j ∈ C.locus := by
  by_contra hn
  apply hj
  apply (Z.main j.1).row_zero j.2
  intro i hi
  by_contra ne
  obtain ⟨he, hm⟩ := C.matching j.1 j.2 i hi
  apply hn
  rw [value, ← he]
  exact hm (Z.essential_of_ne laws coh disc hf i ne)

private theorem extend [ZeroDimensionalSpace T] {S : Set T} {U : Set S}
    (ho : IsOpen U) (hc : IsCompact U) : ∃ V : Set T, IsClopen V ∧ Subtype.val ⁻¹' V = U := by
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.mp ho
  let K : Set T := Subtype.val '' (Subtype.val ⁻¹' O : Set S)
  have hK : IsCompact K := hc.image continuous_subtype_val
  have sub : K ⊆ O := Set.image_preimage_subset _ _
  choose B hB using fun x : K => exists_isClopen_mem_of_isOpen hO (sub x.property)
  have cover : K ⊆ ⋃ x, B x := fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, (hB ⟨x, hx⟩).2.1⟩
  obtain ⟨I, hI⟩ := hK.elim_finite_subcover B (fun x => (hB x).1.isOpen) cover
  refine ⟨⋃ i ∈ I, B i, I.finite_toSet.isClopen_biUnion (fun i _ => (hB i).1), ?_⟩
  ext x
  exact ⟨fun hx => Set.iUnion₂_subset (fun i _ => (hB i).2.2) hx, fun hx => hI ⟨x, hx, rfl⟩⟩

include coh disc in
theorem cutoff [ZeroDimensionalSpace T] (f : Z.X.tests.Test)
    (hf : Z.X.tests.classOf f ∈ (Z.diagram laws).cuspidal)
    (U : Set C.locus) (ho : IsOpen U) (hc : IsCompact U) :
    ∃ g, Z.X.tests.classOf g ∈ (Z.diagram laws).cuspidal ∧
      ∀ j, ((Z.diagram laws).over (Z.rows laws) (C.label laws) U j →
        (Z.diagram laws).regularRow (Z.rows laws) j g = (Z.diagram laws).regularRow (Z.rows laws) j f) ∧
        (¬ (Z.diagram laws).over (Z.rows laws) (C.label laws) U j →
          (Z.diagram laws).regularRow (Z.rows laws) j g = 0) := by
  classical
  obtain ⟨V, hV, rfl⟩ := extend ho hc
  refine ⟨(C.pull hV).cut f, Z.cut_mem laws (C.pull hV) hf, ?_⟩
  intro j
  erw [C.row_pull laws hV j, C.over_iff]
  constructor
  · rintro ⟨_, hm⟩
    exact ite_eq_left hm
  · intro hn
    split
    · next hv =>
      by_contra ne
      exact hn ⟨C.row_lands laws coh disc f hf j ne, hv⟩
    · rfl

/-- The solution and the vanishing of the proper orbital evaluations are
required only on an open set in the parameter space around the class. -/
def Germs : Prop :=
  ∀ y ∈ (Z.diagram laws).cuspidalTarget, ∀ a : C.locus, ∃ V : Set T, a.val ∈ V ∧ IsOpen V ∧
    ∃ f : Z.X.tests.Test,
      (∀ p (q : (Z.sourceLevi p).L.regular),
        C.source ((Z.sourceLevi p).L.ambient q).val ∈ V →
          Z.X.tests.orbital ((Z.sourceLevi p).L.ambient q) f = 0) ∧
      ∀ j, C.value laws j ∈ C.locus → C.value laws j ∈ V →
        (Z.diagram laws).regularRow (Z.rows laws) j f =
          (Z.diagram laws).regularEval (Z.rows laws) j y

include coh disc in
theorem comparison [ZeroDimensionalSpace T] [LocallyCompactSpace T] (localData : C.Germs laws) :
    (Z.diagram laws).LocalComparison (Z.rows laws) (C.label laws) := by
  classical
  refine ⟨fun _ hy => C.support laws hy, ?_, C.cutoff laws coh disc⟩
  intro y hy a
  obtain ⟨V, hη, ho, f, vanish, agree⟩ := localData y hy a
  obtain ⟨K, hc, hk, hkv⟩ := exists_compact_subset ho hη
  obtain ⟨B, hb, hηb, hbk⟩ := exists_isClopen_mem_of_isOpen isOpen_interior hk
  have hbc := hc.of_isClosed_subset hb.isClosed (hbk.trans interior_subset)
  have sub : B ⊆ V := hbk.trans (interior_subset.trans hkv)
  refine ⟨Subtype.val ⁻¹' B, hηb, hb.isOpen.preimage continuous_subtype_val,
    C.closed.isClosedEmbedding_subtypeVal.isCompact_preimage hbc, (C.pull hb).cut f, ?_, ?_⟩
  · apply (Z.cuspidal_iff laws _).mpr
    intro p q
    refine ((C.pull hb).normalized Z.X.d ((Z.sourceLevi p).L.ambient q) f).trans ?_
    split
    · next h => exact vanish p q (sub h)
    · rfl
  · intro j hj
    obtain ⟨hl, hm⟩ := (C.over_iff laws _ j).mp hj
    exact (C.row_pull laws hb j f).trans ((ite_eq_left hm).trans (agree j hl (sub hm)))

end LocalFamily.ClassChart
end Langlands.Endoscopy.SimultaneousTransfer
