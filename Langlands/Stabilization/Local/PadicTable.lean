import Langlands.Stabilization.Local.PadicTest
import Langlands.Stabilization.Local.TwistedExceptional

/-! # Simultaneous prescription on finitely many auxiliary rows in MW X.7.7 -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Local.PadicTable

open GroupScheme Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer Weighted
open HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G M : SourceSpace F}

/-- One local Levi, with possibly different auxiliary data and lifts in
the rows. Every contributing representative must be ambient regular. -/
structure Table (L : SourceLevi G M) (J : Type) where
  Y : J → StableSpace F
  A : ∀ j, LocalMatching M (Y j)
  p : ∀ j, (A j).N.rows (Y j).E
  reg : ∀ j, ∀ r ∈ (NormData.consistent ((A j).reps (p j))).reps, r ∈ L.L.regular

namespace Table
variable {L : SourceLevi G M} {J : Type} (T : Table L J)

abbrev reps (j : J) := (NormData.consistent ((T.A j).reps (T.p j))).reps

def point (j : J) (r : ↥(T.reps j)) : Regular G.α :=
  L.L.ambient ⟨r.val, T.reg j r.val r.property⟩

def columns [Fintype J] : Finset (Regular G.α) :=
  Finset.univ.biUnion fun j => (T.reps j).attach.image (T.point j)

/-- The transfer matrix in rational orbital coordinates, including the
inverse component index in the Levi. -/
def row (z : Regular G.α → ℂ) (j : J) : ℂ :=
  ∑ r ∈ (T.reps j).attach,
    ((T.A j).N.extend (T.Y j).E (T.A j).A.Δ (T.p j).val r.val.val *
      (M.D.index r.val : ℂ)⁻¹) * z (T.point j r)

def Compatible [Fintype J] (U : Set (rationalPoints G.G)) (z : Regular G.α → ℂ) : Prop :=
  (∀ p ∈ T.columns, p.val ∉ U → z p = 0) ∧
  ∀ p ∈ T.columns, ∀ q ∈ T.columns, ∀ g, (rationalTwist G.α).conj g p.val = q.val →
    z q = ((G.D.ω g)⁻¹ : ℂˣ).val * z p

end Table

/-- Exactly which values can be prescribed by a single allowed test in an
invariant open set. The test also kills every constant term whose common
regular orbits miss that open set. -/
def Statement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G M : SourceSpace F}
    (t : LocalTriplet G) {L : SourceLevi G M} {J : Type} [Fintype J] (T : Table L J),
    G.D.Coherent → ∀ (laws : DescentLaws.{0}) {Z : Type} [TopologicalSpace Z]
    [T2Space Z] [ZeroDimensionalSpace Z] (Q : OrbitParameter G.α Z)
    (U : Set (rationalPoints G.G)), IsOpen U →
    (∀ g x, (rationalTwist G.α).conj g x ∈ U → x ∈ U) →
    (∀ x ∈ U, Q.value x ∉ Twisted.exceptional t Q.value) →
    ∀ b : J → ℂ, (∃ z, T.Compatible U z ∧ T.row z = b) ↔
      ∃ f : SchwartzBruhat (rationalPoints G.G),
        Function.support f ⊆ U ∧ G.tests.classOf f ∈ Twisted.tests t Q.value ∧
        (∀ j, auxiliaryValue (T.A j) (T.p j) (L.constant laws (G.tests.classOf f)) = b j) ∧
        ∀ {N : SourceSpace F} (B : SourceLevi G N),
          (∀ i : B.L.regular, (B.L.ambient i).val ∉ U) →
          B.constant laws (G.tests.classOf f) = 0

end Langlands.Stabilization.Local.PadicTable
