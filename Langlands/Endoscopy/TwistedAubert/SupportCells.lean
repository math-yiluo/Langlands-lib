import Langlands.Endoscopy.TwistedAubert.WeylTrace
import Langlands.Representation.Geometric.GeometricLemmaProof
import Langlands.Representation.CuspidalSupport.JacquetVanishingHelpers
import Langlands.Representation.CuspidalSupport.JacquetVanishingSubgroups
import Langlands.Representation.CuspidalSupport.MinimalConjugatingCosetsProof
import Langlands.Representation.Filtration.SubsingletonProof
import Langlands.Representation.Parabolic.InductionSubrepresentation

/-! # Vanishing of split source columns in the induced support filtration -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert
open GeneralLinear Geometric CuspidalSupport Parabolic

universe u v
variable {n : ℕ} {B C : BlockShape n}

/-- If the actual source intersection contains the full Levi, it contains
all its block permutations. -/
theorem whole_of_sourceLevi_top {K : Type u} [Field K]
    (w : MinimalRepresentatives B C) (h : sourceLevi K B C w.val = ⊤) : whole w := by
  apply inf_eq_left.mpr
  intro a ha
  obtain ⟨m,hm⟩ := (permutation_mem_levi_iff (R := K) B a).mpr ha
  have hm' : m ∈ sourceLevi K B C w.val := h ▸ Subgroup.mem_top _
  change permutation n K w.val * B.leviEmbedding K m * (permutation n K w.val)⁻¹ ∈
    C.leviSubgroup K at hm'
  rw [hm,← map_inv,← map_mul,← map_mul] at hm'
  exact (permutation_mem_levi_iff C _).mp hm'

variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} {D : E.TopologicalData}

/-- A support ordering with a specified minimal representative for each cell. -/
structure SupportOrder (D : E.TopologicalData) (B C : BlockShape n) where
  length : ℕ
  index : Fin length ≃ MinimalRepresentatives B C
  cells : letI := D.topology
    OrderedDoubleCosets (B.parabolic E.Carrier) (C.parabolic E.Carrier) length
  minimal : letI := D.topology
    ∀ i, cells.representative i = permutation n E.Carrier (index i).val

namespace SupportOrder

theorem exists_order (D : E.TopologicalData) (B C : BlockShape n) (hn : 0 < n) :
    Nonempty (SupportOrder D B C) := by
  let := D.topology
  let := D.valuativeRel
  let := D.localField
  let := D.fieldT2
  let := D.generalLinearNonarchimedean n
  let := D.generalLinearLocallyCompactSpace n
  let := D.generalLinearT2Space n
  let := D.generalLinearSigmaCompactSpace n
  have h := padicParabolicBruhat p E n hn B C
  have hf : Finite (DoubleCoset.Quotient
      (B.parabolic E.Carrier : Set (GeneralLinear n E.Carrier))
      (C.parabolic E.Carrier : Set (GeneralLinear n E.Carrier))) :=
    Finite.of_surjective _ h.surjective
  obtain ⟨m,⟨s⟩⟩ := (closedSubgroupOrbitOrdering_of_finiteOrbitOrdering
    Langlands.Topology.finiteOrbitOrdering) (GeneralLinear n E.Carrier)
    (B.parabolic E.Carrier) (C.parabolic E.Carrier)
    (B.isClosed_parabolic E.Carrier) (C.isClosed_parabolic E.Carrier) hf
  obtain ⟨e,t,ht⟩ := minimalPermutationOrdering B C s h
  exact ⟨⟨m,e,t,ht⟩⟩

variable (L : SupportOrder D B C)

/-- The geometric lemma's support-image filtration on the normalized Jacquet module. -/
def jacquet : letI := D.topology
    ∀ A : SmoothRep.{0,u,v} ℂ (B.Levi E.Carrier),
      ObjectRepFiltration ((jacquetInductionFunctor D B C).obj A) L.length :=
  letI := D.topology
  fun A => objectFiltrationAt (parabolicJacquetSupportFiltration D B C L.cells) A

theorem jacquet_vanish (hn : 0 < n) : letI := D.topology
    ∀ A : SmoothRep.{0,u,v} ℂ (B.Levi E.Carrier), IsLeviQuasicuspidal B A.representation →
    ∀ i, ¬ whole (L.index i) → Subsingleton ((L.jacquet A).gradedRepresentation i) := by
  let := D.topology
  intro A hA i hi
  choose S hS using fun w => (padicStandardIntersectionsTheorem p E n hn B C w).1
  choose R hR using fun w => (padicStandardIntersectionsTheorem p E n hn B C w).2
  obtain ⟨e⟩ := padicParabolicSupportGradedTheorem.{u,v} p E D n hn B C _ L.index
    L.cells L.minimal S R hS hR i
  have hp : refinedParabolic E.Carrier B (S (L.index i)) ≠ ⊤ := by
    intro ht
    exact hi (whole_of_sourceLevi_top (L.index i) ((hS _).2.1.trans
      (refinedLevi_eq_top_of_refinedParabolic_eq_top B _ ht)))
  have hz := geometricPieceFunctor_subsingleton_of_proper_source E D B C (L.index i).val
    (S _) (R _) (hS _).2.1 (hR _).2.1 A hA hp
  exact ⟨fun x y => (Representation.equivOfIso (e.app A)).toLinearEquiv.injective
    (hz.elim _ _)⟩

end SupportOrder

variable {k : ℕ} {V : Rep.{v} ℂ (C.Levi E.Carrier)}

/-- Smooth normalized induction of the filtration, by the pointwise condition
on values in the steps. -/
def inducedSteps (D : E.TopologicalData) (C : BlockShape n)
    {V : Rep.{v} ℂ (C.Levi E.Carrier)} (s : ObjectRepFiltration V k) :
    letI := D.topology
    letI := D.generalLinearTopologicalGroup n
    ObjectRepFiltration (Rep.of (D.normalizedParabolicInduced C V.ρ)) k := by
  let := D.topology
  let := D.generalLinearTopologicalGroup n
  refine ObjectRepFiltration.ofSubrepresentations
    (fun i => normalizedInducedSubrepresentation D C V.ρ (s.subrepresentation i)) ?_ ?_ ?_
  · exact fun _ _ hij _ hx g => s.monotone_subrepresentation hij (hx g)
  · rw [s.subrepresentation_zero,normalizedInducedSubrepresentation_bot]
  · rw [s.subrepresentation_last,normalizedInducedSubrepresentation_top]

theorem inducedSteps_vanish (D : E.TopologicalData) (s : ObjectRepFiltration V k)
    (i : Fin k) (hz : Subsingleton (s.gradedRepresentation i)) :
    letI := D.topology
    letI := D.generalLinearTopologicalGroup n
    Subsingleton ((inducedSteps D C s).gradedRepresentation i) := by
  let := D.topology
  let := D.generalLinearTopologicalGroup n
  let t := inducedSteps D C s
  have zero (w : t.gradedRepresentation i) : w = 0 := by
    obtain ⟨x,rfl⟩ := t.gradedProjection_surjective i w
    exact (t.gradedProjection_eq_zero_iff i x).mpr fun g =>
      s.subrepresentation_succ_le_of_subsingleton i (x.property g)
  exact ⟨fun x y => (zero x).trans (zero y).symm⟩

theorem SupportOrder.induced_vanish (L : SupportOrder D B C) (hn : 0 < n) :
    letI := D.topology
    letI := D.generalLinearTopologicalGroup n
    ∀ A : SmoothRep.{0,u,v} ℂ (B.Levi E.Carrier), IsLeviQuasicuspidal B A.representation →
    ∀ i, ¬ whole (L.index i) →
      Subsingleton ((inducedSteps D C (L.jacquet A)).gradedRepresentation i) := by
  let := D.topology
  let := D.generalLinearTopologicalGroup n
  exact fun A hA i hi => inducedSteps_vanish D (L.jacquet A) i (L.jacquet_vanish hn A hA i hi)

end Langlands.Endoscopy.TwistedAubert
