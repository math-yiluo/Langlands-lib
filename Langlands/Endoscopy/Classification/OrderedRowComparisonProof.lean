import Langlands.Endoscopy.Classification.OrderedRowComparison
import Langlands.Endoscopy.Classification.OrderedPinningProof

/-! # Coefficients at the given permutations of a common row -/
noncomputable section
open CategoryTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Classification.PacketTable.Orbital
open Langlands.GroupScheme SimultaneousTransfer LocalGroup
open scoped PointInstances
attribute [local instance high] LocalGroup.conjugation
universe g z
variable {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {m n : Datum F}
    {R : n.N.Pairs n.E → m.N.Pairs m.E → Prop}

/-- The calibration in `Based` already aligns the factors on the entire graph. -/
theorem Datum.Based.agree (h : m.Based n R) : Nonempty (m.Agreement n R) := by
  cases h with
  | align p T H => exact Datum.orderedPinning m p T H

namespace Datum

/-- Pull the actual terms back to the list of occurrences. -/
def reindex {X : Type*} (b : Bifactor F X) {I : Type*} (p : I → X) : Bifactor F I :=
  ⟨fun i => b.roots (p i), fun i j => b.cycles (p i) (p j)⟩

omit [CharZero F] in
theorem reindex_factor {X : Type*} {b : Bifactor F X} {d : X → ℂˣ}
    (h : b.IsFactor d) {I : Type*} (p : I → X) (c : ℂˣ) :
    (reindex b p).IsFactor (fun i => c * d (p i)) := by
  intro i j
  change c * d (p i) * (c * d (p j))⁻¹ = b.relative (p i) (p j)
  rw [mul_inv, mul_mul_mul_comm, mul_inv_cancel, one_mul]
  exact h (p i) (p j)

/-- Restrict the graph comparison to two measured fibres. Only the source
bijection needs to respect the relation on matching pairs. -/
theorem Agreement.restriction (H : m.Agreement n R) {I J K T : Type}
    (l : n.Fibre I) (r : m.Fibre J) {u : I → ℂ} {v : J → ℂ} {s : K → ℂ} {t : T → ℂ}
    (hl : l.Reads u s) (hr : r.Reads v t) (e : I ≃ J) (q : K ≃ T)
    (he : ∀ i, R (l.pair i) (r.pair (e i))) :
    RestrictionFactors F u v e (l.scale / r.scale) ∧
      ∀ i, s i = ((l.scale / r.scale : ℂˣ) : ℂ) * t (q i) := by
  let p : I → m.Graph n R := fun i => ⟨(l.pair i, r.pair (e i)), he i⟩
  constructor
  · refine ⟨reindex H.common p, reindex m.A.relative r.pair,
      fun i => l.scale * n.reduced (l.pair i), fun j => r.scale * m.reduced (r.pair j),
      hl.1, hr.1, reindex_factor H.factor p l.scale,
      reindex_factor (orderedCoefficients.{g,0} m).1 r.pair r.scale,
      fun i => H.rightRoots (p i), fun i j => H.rightCycles (p i) (p j), ?_⟩
    rintro ⟨i⟩
    have hi : n.reduced (l.pair i) = m.reduced (r.pair (e i)) := H.absolute (p i)
    refine ⟨i, ?_⟩
    dsimp only
    rw [hi, ← mul_assoc, div_mul_cancel]
  · intro i
    rw [hl.2, hr.2, ← Units.val_mul, div_mul_cancel]

end Datum

theorem orderedRowComparison : OrderedRowComparisonStatement.{g,z} := by
  intro F _ _ _ _ _ I P N G J K O T L m central tori C h k hs ht D W based p gamma delta
    I' P' N' G' J' K' i j l s t v A U V S B E dl dr e q he c
  obtain ⟨H⟩ := based.agree
  have hl := (Datum.orderedCoefficients.{g,g} L.entry.m).2.2
    L.classes L.source L.target gamma A U V dl
  have hr := (Datum.orderedCoefficients.{g,g} m).2.2 C hs ht delta S B E dr
  -- The upper parameter is the image of the lower one under the auxiliary inclusion.
  exact H.restriction _ _ hl hr e q fun a => ⟨he a, 1, twistedSpace_conj_one _ _⟩

end Langlands.Endoscopy.Classification.PacketTable.Orbital
