import Langlands.Endoscopy.Weighted.PinnedLevelDescent
import Langlands.Endoscopy.Weighted.PinnedFrameChart
import Langlands.Endoscopy.Weighted.PinnedHitSupport

/-! # Frames with simultaneous levels on the two branches of integral support -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped ValuativeRel CategoryTheory.MonObj NNReal
namespace Langlands.Endoscopy.Weighted.Unramified
open GroupScheme GaloisPointComparison CharZeroLocalField LocalGalois LocalGalois.Separable
  Langlands.AlgebraicGeometry.PointTopology
open CentralizerArrangement.CoverCells.Heights.Measures DiagramUnramifiedCharts
open Langlands.Geometry.Building TwistedConjugacy
open DiagramReferenceCoordinates DiagramUnramifiedAlignment
attribute [local instance] diagramTopology affineGroup twistedLeviTopology PinnedField.topology
attribute [local instance] affineSource affineTarget affineEndo affineFixed

universe v e a b d t
set_option maxRecDepth 6000
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {P : InducedRegular.{a,b,d,0,e,0} F}
  {j : P.L.rows.regular}
namespace PinnedArgument
attribute [instance] affG
variable (A : PinnedArgument.{v,e,a,b,d} P j)

section
variable {A} {I : DiagramJordan A.D A.point}

/-- Choose a descent with simultaneous levels while keeping the match and
its surviving pair. -/
theorem IntegralFrame.exists_levels (H : A.IntegralFrame I) :
    ∃ H' : A.IntegralFrame I, H'.x = H.x ∧ H'.B.Levels := by
  obtain ⟨Z⟩ := H.K.exists_levelDescent H.i A.norms
  exact ⟨{ H with R := Z.descent, B := Z.covers }, rfl, Z.levels⟩

theorem HitFrame.exists_levels (H : A.HitFrame I) :
    ∃ H' : A.HitFrame I, H'.x = H.x ∧ H'.B.Levels := by
  obtain ⟨Z⟩ := H.K.exists_levelDescent ⟨_, H.survives⟩ A.norms
  exact ⟨{ H with R := Z.descent, B := Z.covers }, rfl, Z.levels⟩

/-- The common chart and one comparison at an enumerated survivor. -/
structure IntegralFrame.GeometricTest (H : A.IntegralFrame I) where
  pin : H.Pinned
  reading : pin.Reading
  chamber : pin.Z.shift.n.RationalChamber
  p : DiagramOriginalPosition A.T
  s : (p.original A.J.action).datum.Y →+ Additive ℂˣ
  endoscopy : (p.original A.J.action).ReferenceEndoscopy s
  y : Fin H.n
  comparison : A.L.GeometricJordan A.q p s I (reading.transfer y).transfer

end

/-- It suffices to realize a chart on some choice of frame after a hit
with simultaneous levels and failure of the position test. -/
def LevelTests : Prop := ∀ I : DiagramJordan A.D A.point,
  (∃ H : A.HitFrame I, H.B.Levels) → IsEmpty (A.L.PositionedDiagram A.q I) →
  ∃ H : A.IntegralFrame I, Nonempty H.GeometricTest

variable (ht : PinnedTorsionCoordinatesStatement) (hs : DiagramTwistedSupportStatement)

include ht hs in
theorem exclude_with_levels (tr : A.LevelTests) (h : ¬ A.PositionedHit) :
    FullExclusion.{v,e,a,b,d,0} P j := by
  intro i k hk g hg
  have hx := A.L.pair k (P.L.p i) (P.L.q j.val) hk
  obtain ⟨I, H, -⟩ := A.hit_decomposition (A.row.complete (P.L.p i) hx) ⟨g, hg⟩
  obtain ⟨H', -, hl⟩ := H.exists_levels
  have hz : IsEmpty (A.L.PositionedDiagram A.q I) :=
    not_nonempty_iff.mp fun hI => h ⟨I, ⟨H'⟩, hI⟩
  obtain ⟨_, ⟨M⟩⟩ := tr I ⟨H', hl⟩ hz
  exact ⟨M.reading.twists, ⟨M.reading.geometric ht hs hz M.chamber M.endoscopy M.comparison⟩⟩

variable {n : P.Y} (X : AuxiliaryArgument.{e,a,b,d,t} P j n)

def ProjectedTests : Prop :=
  ∀ c, X.rows.height.v c * X.rows.height.y (X.p j.val) ∈
      X.rows.height.h '' (P.aux n).ordinary.coset →
    X.MissAt c ∨ ∃ D : A.ProjectedFrame X c, D.target.LevelTests

include ht hs in
theorem exclude_projected_tests (H : A.ProjectedTests X) (h : ¬ A.ProjectedHit X) :
    X.FullExclusionAt.{v,e,a,b,d,0,t} := by
  intro c hc
  rcases H c hc with m | ⟨D, tr⟩
  · exact .inl m
  · exact .inr ⟨D.Q, D.q, D.coeff,
      D.target.exclude_with_levels ht hs tr (fun hD => h ⟨c, hc, D, hD⟩)⟩

/-- A position and a descent with levels for a common Jordan decomposition. -/
structure LevelMatch (p : DiagramOriginalPosition A.T) where
  I : DiagramJordan A.D A.point
  matching : A.L.MatchingDescent A.q A.pin p I
  frame : A.IntegralFrame I
  levels : frame.B.Levels

variable (p : DiagramOriginalPosition A.T) (hf : DiagramPinnedFormStatement)
  {s : (p.original A.J.action).datum.Y →+ Additive ℂˣ}
  (he : (p.original A.J.action).ReferenceEndoscopy s)
  (hr : (p.original A.J.action).AmbientRegular A.point)
  (T : RegularDiagramFibre A.C.O A.point)

include hf hs he hr T in
theorem levelMatch_iff : Nonempty (A.LevelMatch p) ↔ A.Supported := by
  constructor
  · rintro ⟨M⟩
    exact IntegralSupport.of_representative M.matching.position.representative
  · intro h
    let I := Exists.choose (show IntegralSupport A.C.Z A.point from h)
    obtain ⟨⟨M⟩, ⟨H⟩⟩ := A.integralFrame_of_support I p hf hs he hr T h
    obtain ⟨H', -, hl⟩ := H.exists_levels
    exact ⟨I, M, H', hl⟩

include ht hs in
theorem zero_of_level_tests (hr' : A.RegularPoint) (h : ¬ A.Supported) (tr : A.LevelTests)
    (aux : ∀ n, ∃ Y : AuxiliaryArgument.{e,a,b,d,t} P j n, A.ProjectedTests Y) :
    (P.sums j).endoscopic = 0 ∧ (P.sums j).transferred = 0 := by
  refine ⟨P.endoscopic_zero_of_raw j ?_,
    (A.exclude_with_levels ht hs tr (fun h' => h (A.supported_of_hit h'))).zero⟩
  intro n
  obtain ⟨Y, hY⟩ := aux n
  exact Y.full_zero (A.exclude_projected_tests ht hs Y hY
    (fun h' => h (A.supported_of_projected Y hr' h')))

section Presentation
open RationalLie CentralProjection SimultaneousTransfer Nonstandard
universe u z k r
variable {E₀ : Type} [Field E₀] [ValuativeRel E₀] {U₀ : ModelField E₀} [CharZero U₀.F]
  {Q : InducedRegular.{a,b,d,0,e,0} U₀.F} {q : Q.L.rows.regular}
  (A₀ : PinnedArgument.{v,e,a,b,d} Q q) (p₀ : DiagramOriginalPosition A₀.T)
  {s₀ : (p₀.original A₀.J.action).datum.Y →+ Additive ℂˣ}

include ht hs hf in
/-- Off integral support only the tests on hits are needed. On support
one obtains a matching descent and levels before calling the expansion. -/
theorem level_presentation (N : ℕ) (he₀ : (p₀.original A₀.J.action).ReferenceEndoscopy s₀)
    (hr₀ : (p₀.original A₀.J.action).AmbientRegular A₀.point)
    (T₀ : RegularDiagramFibre A₀.C.O A₀.point)
    (off : ¬ A₀.Supported → A₀.LevelTests ∧
      ∀ n, ∃ Y : AuxiliaryArgument.{e,a,b,d,t} Q q n, A₀.ProjectedTests Y)
    (onSupport : Nonempty (A₀.LevelMatch p₀) →
      ∃ D : FullExpansion.{v,e,a,b,d,0,t,u,z,k} U₀ Q q,
        Nonempty (D.Models.{v,e,a,b,d,0,t,u,z,k,r} N)) :
    ∃ G : FullSupport.{v,e,a,b,d,0,t,u,z,k} U₀ Q q,
      G.Models.{v,e,a,b,d,0,t,u,z,k,r} N := by
  by_cases h : A₀.Supported
  · obtain ⟨D, m⟩ := onSupport ((A₀.levelMatch_iff hs p₀ hf he₀ hr₀ T₀).mpr h)
    exact ⟨.compact D, m⟩
  obtain ⟨tr, aux⟩ := off h
  refine ⟨.vanishing (A₀.exclude_with_levels ht hs tr
    (fun hm => h (A₀.supported_of_hit hm))) ?_, trivial⟩
  intro n
  obtain ⟨Y, hY⟩ := aux n
  exact ⟨Y, A₀.exclude_projected_tests ht hs Y hY
    (fun hp => h (A₀.supported_of_projected Y T₀.endoscopic hp))⟩

end Presentation
end PinnedArgument
end Langlands.Endoscopy.Weighted.Unramified
