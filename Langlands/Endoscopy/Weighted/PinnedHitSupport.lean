import Langlands.Endoscopy.Weighted.PinnedHitTransfer
import Langlands.Endoscopy.Weighted.PinnedProjectedSupport

/-! # Integral positions with a hit in the main or auxiliary rows -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped ValuativeRel CategoryTheory.MonObj NNReal
namespace Langlands.Endoscopy.Weighted.Unramified.PinnedArgument
open GroupScheme GaloisPointComparison CharZeroLocalField
open SimultaneousTransfer RationalLie CentralProjection Nonstandard
attribute [local instance] diagramTopology

universe v e a b d t u z k r
set_option maxRecDepth 6000
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Project
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {P : InducedRegular.{a,b,d,0,e,0} F}
  {j : P.L.rows.regular} {n : P.Y}
  (A : PinnedArgument.{v,e,a,b,d} P j)

/-- A matching conjugate meets the unit and the endoscopic torsion part
can be positioned integrally. -/
def PositionedHit : Prop :=
  ∃ I : DiagramJordan A.D A.point, Nonempty (A.HitFrame I) ∧
    Nonempty (A.L.PositionedDiagram A.q I)

theorem supported_of_hit (h : A.PositionedHit) : A.Supported := by
  obtain ⟨I, ⟨H⟩, hz⟩ := h
  obtain ⟨T⟩ := H.regular
  exact (A.supported_iff T).mpr ⟨I, hz⟩

theorem exclude_of_no_hit (ht : PinnedTorsionCoordinatesStatement) (tr : A.FrameTransfers)
    (h : ¬ A.PositionedHit) : FullExclusion.{v,e,a,b,d,0} P j := by
  intro i k hk g hg
  have hx := A.L.pair k (P.L.p i) (P.L.q j.val) hk
  obtain ⟨I, H, -⟩ := A.hit_decomposition (A.row.complete (P.L.p i) hx) ⟨g, hg⟩
  obtain ⟨T⟩ := H.regular
  exact A.frame_exclusion ht tr (fun hs => h ⟨I, ⟨H⟩, A.position hs T I⟩) i k hk g hg

theorem positioned_hit_of_nonzero (ht : PinnedTorsionCoordinatesStatement)
    (tr : A.FrameTransfers) (h : (P.sums j).transferred ≠ 0) : A.PositionedHit :=
  Classical.byContradiction fun hn => h (A.exclude_of_no_hit ht tr hn).zero

/-- A translated auxiliary row at an attained height, with the
character included in the comparison of coefficients. -/
structure ProjectedFrame (X : AuxiliaryArgument.{e,a,b,d,t} P j n) (c : (P.aux n).C) where
  Q : InducedRegular.{a,b,d,0,e,0} F
  q : Q.L.rows.regular
  target : PinnedArgument.{v,e,a,b,d} Q q
  coeff : (⟨(P.aux n).aux, (P.aux n).ordinary, X.rows.translatedRow X.index c⟩ :
      Σ R : Tests.{a,b}, Ordinary R × (R.Index →₀ ℂ)) =
    ⟨Q.A, Q.R, (↑((P.aux n).χ c) : ℂ) • Q.L.rows.coeff q⟩
  projects : A.Projects target

variable (X : AuxiliaryArgument.{e,a,b,d,t} P j n)

def ProjectedFrames : Prop :=
  ∀ c, X.rows.height.v c * X.rows.height.y (X.p j.val) ∈
      X.rows.height.h '' (P.aux n).ordinary.coset →
    X.MissAt c ∨ ∃ D : A.ProjectedFrame X c, D.target.FrameTransfers

def ProjectedHit : Prop :=
  ∃ c, X.rows.height.v c * X.rows.height.y (X.p j.val) ∈
      X.rows.height.h '' (P.aux n).ordinary.coset ∧
    ∃ D : A.ProjectedFrame X c, D.target.PositionedHit

theorem exclude_projected (ht : PinnedTorsionCoordinatesStatement) (H : A.ProjectedFrames X)
    (h : ¬ A.ProjectedHit X) : X.FullExclusionAt.{v,e,a,b,d,0,t} := by
  intro c hc
  rcases H c hc with m | ⟨D, tr⟩
  · exact .inl m
  · exact .inr ⟨D.Q, D.q, D.coeff,
      D.target.exclude_of_no_hit ht tr (fun hD => h ⟨c, hc, D, hD⟩)⟩

theorem supported_of_projected (hr : A.RegularPoint) (h : A.ProjectedHit X) : A.Supported := by
  obtain ⟨_, -, D, hd⟩ := h
  exact A.supported_of_lift D.target hr D.projects (D.target.supported_of_hit hd)

theorem zero_of_frames (ht : PinnedTorsionCoordinatesStatement) (hr : A.RegularPoint)
    (h : ¬ A.Supported) (tr : A.FrameTransfers)
    (aux : ∀ n, ∃ X : AuxiliaryArgument.{e,a,b,d,t} P j n, A.ProjectedFrames X) :
    (P.sums j).endoscopic = 0 ∧ (P.sums j).transferred = 0 := by
  refine ⟨P.endoscopic_zero_of_raw j ?_, A.zero_of_frame_transfers ht tr h⟩
  intro n
  obtain ⟨X, hx⟩ := aux n
  exact X.full_zero (A.exclude_projected X ht hx (fun hp => h (A.supported_of_projected X hr hp)))

end Project

variable {E : Type} [Field E] [ValuativeRel E] {U : ModelField E} [CharZero U.F]
  {P : InducedRegular.{a,b,d,0,e,0} U.F} {j : P.L.rows.regular}
  (A : PinnedArgument.{v,e,a,b,d} P j)

/-- The expansion is used only at an integral position witnessed by a
hit in the main row or at an attained height of the auxiliary tower. -/
theorem frame_presentation (N : ℕ) (ht : PinnedTorsionCoordinatesStatement) (hr : A.RegularPoint)
    (tr : A.FrameTransfers)
    (aux : ¬ A.PositionedHit →
      ∀ n, ∃ X : AuxiliaryArgument.{e,a,b,d,t} P j n, A.ProjectedFrames X)
    (expand : A.Supported → (A.PositionedHit ∨
      ∃ n, ∃ X : AuxiliaryArgument.{e,a,b,d,t} P j n, A.ProjectedHit X) →
        ∃ D : FullExpansion.{v,e,a,b,d,0,t,u,z,k} U P j,
          Nonempty (D.Models.{v,e,a,b,d,0,t,u,z,k,r} N)) :
    ∃ G : FullSupport.{v,e,a,b,d,0,t,u,z,k} U P j, G.Models.{v,e,a,b,d,0,t,u,z,k,r} N := by
  by_cases hm : A.PositionedHit
  · obtain ⟨D, hD⟩ := expand (A.supported_of_hit hm) (.inl hm)
    exact ⟨.compact D, hD⟩
  by_cases hp : ∃ n, ∃ X : AuxiliaryArgument.{e,a,b,d,t} P j n, A.ProjectedHit X
  · obtain ⟨n, X, hx⟩ := hp
    obtain ⟨D, hD⟩ := expand (A.supported_of_projected X hr hx) (.inr ⟨n, X, hx⟩)
    exact ⟨.compact D, hD⟩
  refine ⟨.vanishing (A.exclude_of_no_hit ht tr hm) ?_, trivial⟩
  intro n
  obtain ⟨X, hx⟩ := aux hm n
  exact ⟨X, A.exclude_projected X ht hx (fun h => hp ⟨n, X, h⟩)⟩

end Langlands.Endoscopy.Weighted.Unramified.PinnedArgument
