import Langlands.BaseChange.CyclicJacquetSteinbergPiece
import Langlands.Representation.Filtration.SingleSurvivingGrade
import Langlands.Representation.Geometric.GeometricLemmaProof
import Langlands.Representation.Geometric.IdentityCellQuotientProof

/-!
# The table filtration of the cyclic Steinberg Jacquet module

Each minimal representative occurs once and contributes the product of
normalized inductions from the Steinberg cuts of its table.
-/

noncomputable section

namespace Langlands.BaseChange.CyclicJacquetTableRefinement

open GeneralLinear Geometric FiniteTensor CyclicPrincipalSeriesRowFactorization
open Unramified CategoryTheory

universe u v

attribute [local instance] heckeFieldTopology
attribute [local irreducible] source target

set_option hygiene false in
local notation "T" => F.canonicalTopologicalData

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
  {m r d : ℕ} (h : m + 1 = r * (d + 1)) (ζ : ℂˣ) (C : BlockShape (m + 1))

/-- The smooth inducing tensor of the centered Steinberg twists. -/
def cyclicSteinbergInducingTensor : SmoothRep.{0, u, max u v} ℂ ((rowShape h).Levi F.Carrier) :=
  externalSmoothObject (steinbergSourceRow.{u, v} F h ζ)

/-- The actual normalized Jacquet action of the cyclic Steinberg induction. -/
def cyclicSteinbergJacquetRep : Rep.{max u v} ℂ (C.Levi F.Carrier) :=
  (jacquetInductionFunctor.{u, max u v} T (rowShape h) C).obj
    (cyclicSteinbergInducingTensor.{u, v} F h ζ)

/-- The actual cyclic Steinberg Jacquet module has a finite filtration indexed
by the intersection tables, with the specified normalized induction factors. -/
def CyclicSteinbergJacquetFiltrationStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) {m r d : ℕ}
    (h : m + 1 = r * (d + 1)) (ζ : ℂˣ) (C : BlockShape (m + 1)),
    ∃ (k : ℕ) (e : Fin k ≃ MinimalRepresentatives (rowShape h) C)
      (s : ObjectRepFiltration (cyclicSteinbergJacquetRep.{u, v} F h ζ C) k),
      ∀ j, Nonempty ((s.gradedRepresentation j).ρ.Equiv
        (steinbergTableRepresentation.{u, v} F h ζ (e j)))

set_option maxHeartbeats 6000000 in
private theorem filtration_of_tablePieces (T₀ : F.TopologicalData) {n : ℕ} (hn : 0 < n)
    (B C : BlockShape n) :
    letI := T₀.topology
    ∀ (X : SmoothRep.{0, u, v} ℂ (B.Levi F.Carrier))
      (P : MinimalRepresentatives B C → Rep.{max u v} ℂ (C.Levi F.Carrier)),
      (∀ w, let hI := cyclicJacquetTableRefinement F.Carrier w
        Nonempty (((geometricPieceFunctor T₀ B C w.1 (source w) (target w)
          hI.1.2.1 hI.2.2.1).obj X).ρ.Equiv (P w).ρ)) →
      ∃ (k : ℕ) (e : Fin k ≃ MinimalRepresentatives B C)
        (s : ObjectRepFiltration ((jacquetInductionFunctor T₀ B C).obj X) k),
        ∀ j, Nonempty ((s.gradedRepresentation j).ρ.Equiv (P (e j)).ρ) := by
  let := T₀.topology
  intro X P hP
  obtain ⟨S, R, hS, hR, k, e, perm, s, hs⟩ :=
    padicGeometricLemma.{u, v} p F T₀ n hn B C
  refine ⟨k, perm.trans e, s.atObject X, ?_⟩
  intro j
  let w := e (perm j)
  let hI := cyclicJacquetTableRefinement F.Carrier w
  have hs' : S w = source w :=
    blockRefinement_eq_of_refinedLevi_eq B ((hS w).2.1.symm.trans hI.1.2.1)
  have hr' : R w = target w :=
    blockRefinement_eq_of_refinedLevi_eq C ((hR w).2.1.symm.trans hI.2.2.1)
  have hp' := geometricPieceFunctor_refinement_congr.{u, v} T₀ B C w.1
    hs' hr' (hS w).2.1 (hR w).2.1 hI.1.2.1 hI.2.2.1
  obtain ⟨iso⟩ := hs j
  have iso' : (s.graded j).obj X ≅
      (geometricPieceFunctor T₀ B C w.1 (S w) (R w) (hS w).2.1 (hR w).2.1).obj X :=
    iso.app X
  rw [hp'] at iso'
  exact ⟨(Representation.equivOfIso iso').trans (hP w).some⟩

set_option maxHeartbeats 3000000 in
private theorem steinbergTableEquiv (w : MinimalRepresentatives (rowShape h) C) :
    let hI := cyclicJacquetTableRefinement F.Carrier w
    Nonempty (((geometricPieceFunctor T (rowShape h) C w.1 (source w) (target w)
      hI.1.2.1 hI.2.2.1).obj (cyclicSteinbergInducingTensor.{u, v} F h ζ)).ρ.Equiv
      (steinbergTableRepresentation.{u, v} F h ζ w)) := by
  let hI := cyclicJacquetTableRefinement F.Carrier w
  unfold cyclicSteinbergInducingTensor
  exact ⟨steinbergGeometricPieceEquiv.{u, v} F h ζ w hI.1.2.1 hI.2.2.1⟩

set_option maxHeartbeats 6000000 in
theorem cyclicSteinbergJacquetFiltration : CyclicSteinbergJacquetFiltrationStatement.{u, v} := by
  intro p hp F m r d h ζ C
  unfold cyclicSteinbergJacquetRep
  exact filtration_of_tablePieces.{u, max u v} F T (Nat.succ_pos m) (rowShape h) C
    (cyclicSteinbergInducingTensor.{u, v} F h ζ)
    (fun w => Rep.of (steinbergTableRepresentation.{u, v} F h ζ w))
    (steinbergTableEquiv.{u, v} F h ζ C)

end Langlands.BaseChange.CyclicJacquetTableRefinement
