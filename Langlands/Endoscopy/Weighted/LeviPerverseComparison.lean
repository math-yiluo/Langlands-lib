import Langlands.Endoscopy.Weighted.PerverseTwistedSum
import Langlands.Endoscopy.Weighted.FineStableReconstruction

/-! # Perverse comparisons for central twists at a Levi -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Langlands.Henniart.Laumon
set_option maxHeartbeats 2000000
universe u

namespace WeilTrace
open AlgebraicGeometry CategoryTheory Langlands.Ngo.Nonstandard Langlands.Geometry.Perverse
open scoped CategoryTheory.Obj
attribute [local instance 30000] adicDerived

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (φ : PadicAlgCl ℓ →+* ℂ) {ι : Type*} [Fintype ι]

section
variable (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
  [IsSeparated X.hom]
local instance : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
local instance : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
local instance : IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›

/-- The given scalars are traces at a common rational point, with perverse comparison
on an open of the base and no boundary subquotients. -/
def OpenRealizationAt (coarse : ℂ) (r : ι → ℕ) (fine : ι → ℂ) : Prop :=
  ∃ (y : X.hom.fieldPoints (FiniteField.galoisExtension k 1)) (K : Db ℓ X.left)
    (F : ι → WeilComplex k ℓ X.left), OpenSum ℓ X K r F ∧
      φ (arithmeticTrace ℓ X 1 y K) = coarse ∧ ∀ i, φ ((F i).traceFunction 1 y) = fine i
end

/-- Existence of a base carrying an open comparison with the prescribed traces. -/
def OpenRealization (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime]
    [Fact (ringChar k ≠ ℓ)] (φ : PadicAlgCl ℓ →+* ℂ) {ι : Type*} [Fintype ι]
    (coarse : ℂ) (r : ι → ℕ) (fine : ι → ℂ) : Prop :=
  ∃ (X : Over (Spec (.of k))) (_ : LocallyOfFiniteType X.hom) (_ : QuasiCompact X.hom)
    (_ : IsSeparated X.hom), OpenRealizationAt ℓ φ X coarse r fine

theorem OpenRealization.eq_sum {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    {φ : PadicAlgCl ℓ →+* ℂ} {coarse : ℂ} {r : ι → ℕ} {fine : ι → ℂ}
    (H : OpenRealization k ℓ φ coarse r fine) :
    coarse = ∑ i, (Nat.card k : ℂ) ^ r i * fine i := by
  obtain ⟨X, hX, hq, hs, y, K, F, h, hc, hf⟩ := H
  rw [← hc, h.map_trace_one y φ]
  exact Finset.sum_congr rfl fun i _ => congrArg (_ * ·) (hf i)

end WeilTrace

namespace LeviCoset.TraceData
open CentralProjection EndoscopicLifts WeilTrace
open scoped Classical
attribute [local instance] CorootSystem.ellipticFintype

variable {ι : Type*} [PartialOrder ι] [OrderBot ι] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {G : LeviSpaces ι E}
  {I T : Type*} [CommGroup T] {D : CorootSystem I T} {M : Set I}
  {X : StableRows G D M} {C : LeviCoset X} {L : ι} (A : C.TraceData L) [Finite I]

/-- Comparison of the original complex at each central twist with its elliptic summands. -/
def Perverse (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime]
    [Fact (ringChar k ≠ ℓ)] (φ : PadicAlgCl ℓ →+* ℂ) (d : ℕ) : Prop :=
  ∀ z : (C.lifts L).M, OpenRealization k ℓ φ (A.coarse (QuotientGroup.mk z))
    (fun s : {s : A.R.Fine // A.AtTwist z s} =>
      d * ((X.face L).roots.val.ncard - (C.node L s.val.1.val).val.ncard))
    (fun s => A.fine s.val)

variable {A} (B : A.NodeTraces)

/-- Comparison for the trivial datum at each eligible node of the coroot tower. -/
def NodeTraces.Perverse (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime]
    [Fact (ringChar k ≠ ℓ)] (φ : PadicAlgCl ℓ →+* ℂ) (d : ℕ) : Prop :=
  ∀ P (h : A.Eligible P) (z : D.center M),
    OpenRealization k ℓ φ (B.coarse P (QuotientGroup.mk z))
      (fun s : {s : (A.nodeRefinement P h).Fine // ∃ u : A.Z.V,
        QuotientGroup.mk (z.val * u.val) = s.2.val.val} =>
          d * (P.val.ncard - (D.child P s.val.1.val).val.ncard))
      (fun s => B.fine (D.child P s.val.1.val))

variable {B} {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  {φ : PadicAlgCl ℓ →+* ℂ} {d : ℕ}

theorem Perverse.decomposition (h : A.Perverse k ℓ φ d) : A.TraceDecomposition (Nat.card k) d :=
  fun z => (h z).eq_sum

theorem NodeTraces.Perverse.decomposition (h : B.Perverse k ℓ φ d) :
    B.Decomposition (Nat.card k) d := fun P hp z => (h P hp z).eq_sum

/-- The elliptic expansion follows from ordinary counts and the two families of open
comparisons. The fine stable counts are recovered by inversion. -/
theorem expansion_of_perverse {Place : Type*} (ha : C.Admitted) (J : ℂ)
    (K : Set Place → Node M → ℂ) (V : Set Place)
    (ho : A.OriginalCount (Nat.card k) d J) (ht : A.Perverse k ℓ φ d)
    (hu : B.Ordinary (Nat.card k) d (K V)) (hs : B.Perverse k ℓ φ d) :
    J = C.endoscopic K V L := by
  have hq : Nat.card k ≠ 0 := Nat.card_pos.ne'
  exact A.expansion hq J K V ho ht.decomposition (B.stableCount ha hq hu hs.decomposition)

end LeviCoset.TraceData
end Langlands.Endoscopy.Weighted
