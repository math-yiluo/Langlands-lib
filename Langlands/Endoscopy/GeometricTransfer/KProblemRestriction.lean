import Langlands.Endoscopy.GeometricTransfer.KStableTerms

/-! # Restriction of real K-space transfer to a relevant Levi -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ContDiff Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
namespace Langlands.Endoscopy.GeometricTransfer.KOrbital
open Langlands.GroupScheme SimultaneousTransfer Transfer.Archimedean ArchIntegrals.SmoothProblem
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean RealStable

variable {Y Z : RealStable} [IsAffineHom Y.J.X.hom] [IsAffineHom Z.J.X.hom]
  {Q : AuxiliaryParabolic Y.E Z.E}

namespace Component.Term.Comparison
variable {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {α : G ≅ G} {β : M ≅ M}
  {c : Component α} {d : Component β} {T : Term c d}
  {r : c.Rows Y.E} {s : d.Rows Z.E} (H : T.Comparison Y Z r s Q)

include H in
/-- A single component comparison supplies the stable orbit comparison for common rows. -/
theorem linked (p : d.regular s) (q : c.regular r) (h : Q.chart.j p.val.val = q.val.val) :
    RealStable.Linked Y Z Q q.val p.val := by
  have hj : H.C.Q.chart.j p.val.val = q.val.val := by rw [H.target]; exact h
  refine ⟨h, ?_⟩
  rw [← H.target]
  exact (H.compatible.classes p q hj).2

/-- Extract the auxiliary constant term for the given common target chart. -/
def stableTerm (par : Transfer.Archimedean.ParabolicStatement.{0})
    (auxiliary : AuxiliaryParabolicStatement.{0}) : RealStable.LeviTerm Y Z Q where
  A := by
    rw [← H.target]
    exact targetTerm H.C par auxiliary
  iwasawa := by rw [← H.target]; exact H.C.target
  coherent := (c.problem Y r H.upper).measures.target

end Component.Term.Comparison

namespace Terms
variable {K J : MW.KSpace} {C : Data K} {B : Data J} (T : Terms C B)
  (Y Z : RealStable) [IsAffineHom Y.J.X.hom] [IsAffineHom Z.J.X.hom]
  (R : ∀ i, (C i).Rows Y.E) (S : ∀ j, (B j).Rows Z.E) (Q : AuxiliaryParabolic Y.E Z.E)

/-- Lower norm rows admitting a simultaneous ambient norm row in the auxiliary chart. -/
def commonRows (C : Data K) (B : Data J) (R : ∀ i, (C i).Rows Y.E) (S : ∀ j, (B j).Rows Z.E) :
    Set (Regular Z.φ) :=
  {p | p ∈ KOrbital.regular B S ∧ ∃ q : KOrbital.regular C R, Q.chart.j p.val = q.val.val}

/-- The component indices of the Levi embed into the ambient indices. Outside their
image the ambient norm loci on the comparison rows must be empty. -/
structure Comparison where
  injective : Function.Injective T.along
  base : J.family.Index
  chart : ∀ j, (T.term j).Comparison Y Z (R (T.along j)) (S j) Q
  outside : ∀ (p : KOrbital.regular B S) (q : KOrbital.regular C R),
    Q.chart.j p.val.val = q.val.val → ∀ i ∉ Set.range T.along,
      (C i).emptyLocus Y (R i) ⟨q.val, q.property i⟩

namespace Comparison
variable {T Y Z R S Q} (H : T.Comparison Y Z R S Q)

include H in
theorem linked (p : KOrbital.regular B S) (q : KOrbital.regular C R)
    (h : Q.chart.j p.val.val = q.val.val) : RealStable.Linked Y Z Q q.val p.val :=
  (H.chart H.base).linked ⟨p.val, p.property H.base⟩ ⟨q.val, q.property (T.along H.base)⟩ h

include H in
theorem dense (hd : Dense (commonRows Y Z Q C B R S)) : Dense (RealStable.common Y Z Q) := by
  apply hd.mono
  rintro p ⟨hp, q, h⟩
  exact ⟨q.val, H.linked ⟨p, hp⟩ q h⟩

attribute [local instance] indexFintype

include H in
/-- The Levi sum is the ambient sum after removing the components without norms. -/
theorem rows (orbit : Transfer.Archimedean.ParabolicOrbitStatement.{0})
    (p : KOrbital.regular B S) (q : KOrbital.regular C R) (h : Q.chart.j p.val.val = q.val.val)
    (f : (invariant C).tests.Test) :
    (matching B Z.S Z.W Z.k Z.T S).row p (T.raw f) = (matching C Y.S Y.W Y.k Y.T R).row q f := by
  classical
  rw [KOrbital.row, KOrbital.row]
  let a (i : K.family.Index) := (C i).contribution (R i) ⟨q.val, q.property i⟩ (f i)
  calc
    _ = ∑ j, a (T.along j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      exact (H.chart j).contribution orbit ⟨p.val, p.property j⟩
        ⟨q.val, q.property (T.along j)⟩ h (f (T.along j))
    _ = ∑ i ∈ Finset.univ.image T.along, a i := (Finset.sum_image H.injective.injOn).symm
    _ = ∑ i, a i := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      have hn : i ∉ Set.range T.along := by
        rintro ⟨j, rfl⟩
        exact hi (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
      exact (C i).contribution_zero Y (R i) _ (H.outside p q h i hn) _

/-- The comparison on both sides holds for the actual continuous stable restriction
and any source quotient map realizing the indicated component integrals. -/
theorem commute (orbit : Transfer.Archimedean.ParabolicOrbitStatement.{0})
    (D : RealStable.LeviTerm Y Z Q) (hd : Dense (commonRows Y Z Q C B R S)) (hz : Z.ClosedZeros)
    (r : I C →L[ℂ] I B) (hr : T.Realizes r) (L : I C →ₗ[ℂ] Y.SI) (l : I B →ₗ[ℂ] Z.SI)
    (ht : (matching C Y.S Y.W Y.k Y.T R).IsTransfer L)
    (hl : (matching B Z.S Z.W Z.k Z.T S).IsTransfer l) (x : I C) :
    D.restrict (H.dense hd) hz (L x) = l (r x) := by
  obtain ⟨f, rfl⟩ := (invariant C).proj_surjective x
  rw [hr]
  apply Z.eq_of_dense hz hd
  rintro p ⟨hp, q, h⟩
  rw [D.restrict_eval _ _ (H.linked ⟨p, hp⟩ q h)]
  exact (ht f q).trans ((H.rows orbit ⟨p, hp⟩ q h f).symm.trans (hl (T.raw f) ⟨p, hp⟩).symm)

end Comparison
end Terms
end Langlands.Endoscopy.GeometricTransfer.KOrbital
