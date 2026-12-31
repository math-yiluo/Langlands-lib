import Langlands.Endoscopy.GeometricTransfer.KSourceTerms

/-! # Row criteria for automorphisms and Levi occurrences on real K-spaces -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ContDiff Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
namespace Langlands.Endoscopy.GeometricTransfer
open Langlands.GroupScheme SimultaneousTransfer Transfer.Archimedean
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean RealStable

namespace KOrbital
variable {K J : MW.KSpace} (C : Data K) (B : Data J) (Y Z : RealStable)

/-- The matching equation for one real stable quotient. -/
abbrev stableRows (R : ∀ i, (C i).Rows Y.E) := matching C Y.S Y.W Y.k Y.T R

variable (R : ∀ i, (C i).Rows Y.E)

/-- Stable evaluations and transfer sums transform by the same scalar at a dense
set of rows. The ambient lift of a row may depend on the automorphism. -/
def InvariantRows (A : Subgroup (Y.SI ≃ₗ[ℂ] Y.SI)) : Prop :=
  Y.ClosedZeros ∧ ∀ a ∈ A, Dense {p : Regular Y.φ | ∃ h : p ∈ regular C R,
    ∃ q : regular C R, ∃ b : ℂ,
      (∀ y, Y.orbital.tests.eval p (a y) = b * Y.orbital.tests.eval q.val y) ∧
      ∀ f, (stableRows C Y R).row ⟨p, h⟩ f = b * (stableRows C Y R).row q f}

variable {C Y R}

theorem InvariantRows.fixed {A : Subgroup (Y.SI ≃ₗ[ℂ] Y.SI)} (H : InvariantRows C Y R A)
    {L : I C →ₗ[ℂ] Y.SI} (ht : (stableRows C Y R).IsTransfer L) (x : I C) :
    ∀ a ∈ A, a (L x) = L x := by
  intro a ha
  obtain ⟨f, rfl⟩ := (invariant C).proj_surjective x
  apply Y.eq_of_dense H.1 (H.2 a ha)
  rintro p ⟨hp, q, b, he, hr⟩
  exact (he _).trans ((congrArg (b * ·) (ht f q)).trans ((hr f).symm.trans (ht f ⟨p, hp⟩).symm))

attribute [local instance] indexFintype

/-- A component calculation suffices for invariance of the full transfer sum. -/
theorem invariantRows_of_components (A : Subgroup (Y.SI ≃ₗ[ℂ] Y.SI)) (hc : Y.ClosedZeros)
    (hd : ∀ a ∈ A, Dense {p : Regular Y.φ | ∃ h : p ∈ regular C R,
      ∃ q : regular C R, ∃ b : ℂ,
        (∀ y, Y.orbital.tests.eval p (a y) = b * Y.orbital.tests.eval q.val y) ∧
        ∀ i f, (C i).contribution (R i) ⟨p, h i⟩ f =
          b * (C i).contribution (R i) ⟨q.val, q.property i⟩ f}) : InvariantRows C Y R A := by
  refine ⟨hc, fun a ha => (hd a ha).mono ?_⟩
  rintro p ⟨hp, q, b, he, hr⟩
  refine ⟨hp, q, b, he, fun f => ?_⟩
  unfold stableRows
  rw [row, row, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => hr i (f i)

local instance upAffineHom (Y : RealStable) : IsAffineHom Y.J.X.hom := isAffineHom_of_isAffine _

variable (C Y R) (S : ∀ j, (B j).Rows Z.E)
  (par : Transfer.Archimedean.ParabolicStatement.{0}) (auxiliary : AuxiliaryParabolicStatement.{0})

/-- A relevant occurrence has component comparisons over one common target chart.
Both maps are required to come from their test integrals. -/
def RelevantRows (c : I C →L[ℂ] I B) (r : Y.SI →L[ℂ] Z.SI) : Prop :=
  ∃ (T : Terms C B) (Q : AuxiliaryParabolic Y.E Z.E) (H : T.Comparison Y Z R S Q)
    (hd : T.DenseCommon) (hz : ClosedZeros B)
    (ht : Dense (Terms.commonRows Y Z Q C B R S)) (hc : Z.ClosedZeros),
    c = T.restrict par.2 hd hz ∧ r = H.stable par auxiliary ht hc

/-- A stable parabolic integral admitting a dense set of lifts without rational matches. -/
def IrrelevantRows (r : Y.SI →L[ℂ] Z.SI) : Prop :=
  ∃ (Q : AuxiliaryParabolic Y.E Z.E) (D : RealStable.LeviTerm Y Z Q)
    (hd : Dense (RealStable.emptyRows Y Z Q C R)) (hc : Z.ClosedZeros),
    r = D.restrict (RealStable.dense_of_emptyRows hd) hc

variable {C B Y Z R S par auxiliary} {L : I C →ₗ[ℂ] Y.SI} {r : Y.SI →L[ℂ] Z.SI}

theorem RelevantRows.apply {c : I C →L[ℂ] I B} (H : RelevantRows C B Y Z R S par auxiliary c r)
    (ht : (stableRows C Y R).IsTransfer L) {l : I B →ₗ[ℂ] Z.SI}
    (hl : (stableRows B Z S).IsTransfer l) (x : I C) : r (L x) = l (c x) := by
  obtain ⟨T, Q, D, hd, hz, ht', hc, rfl, rfl⟩ := H
  exact D.commute par.2 ((D.chart D.base).stableTerm par auxiliary) ht' hc _
    (T.realizes par.2 hd hz) _ _ ht hl x

theorem IrrelevantRows.apply (H : IrrelevantRows C Y Z R r)
    (ht : (stableRows C Y R).IsTransfer L) (x : I C) : r (L x) = 0 := by
  obtain ⟨Q, D, hd, hc, rfl⟩ := H
  exact D.irrelevant hd hc _ ht x

end KOrbital
end Langlands.Endoscopy.GeometricTransfer
