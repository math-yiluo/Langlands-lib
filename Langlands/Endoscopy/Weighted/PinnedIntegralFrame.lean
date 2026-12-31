import Langlands.Endoscopy.Weighted.IntegralJordanMatch
import Langlands.Endoscopy.Weighted.PinnedFrameRegular
import Langlands.Endoscopy.Weighted.PinnedHitTransfer
import Langlands.Endoscopy.Weighted.PinnedFullBranches

/-! # Descending from integral torsion in a pinned row -/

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

universe v e a b d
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

/-- A frame, a surviving torsion class and the common covering descent
based there. The matched point need not be conjugate into the unit. -/
structure IntegralFrame (I : DiagramJordan A.D A.point) where
  x : A.C.O.diagramLocus A.point
  Q : DiagramFrame A.D
  K : A.L.CompactFamily A.q A.pin I x Q
  i : {k // K.pairs.survives k}
  R : K.Descent i
  B : R.Covers

variable {A} {I : DiagramJordan A.D A.point}

def HitFrame.integralFrame (H : A.HitFrame I) : A.IntegralFrame I :=
  ⟨H.x, H.Q, H.K, ⟨_, H.survives⟩, H.R, H.B⟩

namespace IntegralFrame
open scoped GeometricLie
variable (H : A.IntegralFrame I)

abbrev n := Nat.card {k // H.K.pairs.survives k}
abbrev X := H.R.placement.lower.Classes
abbrev family := H.R.common.lowerFamily H.R.placement.lower

include H in
theorem match_unit : IntegralJordanMatch (P := P.divideAt j A.W.volume A.W.volume_pos)
    (A.J.originChart A.K) A.q := by
  let M := H.R.placement.lower
  let x := GeometricLie.extend (SeparableClosure F) M.H M.x
  let q : H.X := Quotient.mk _ ⟨x.val, MulAction.mem_orbit_self _, x.property⟩
  let i := H.R.common.z.symm H.i
  let V := H.R.common.lowerIntegral M
  exact ⟨_, H.family.classes.locus ⟨i,q⟩, _, (V.row i q).unit, _, (V.ambient i q).2⟩

/-- A compatible cover gives the exponential position without a further
regularity test. -/
def position {y : Fin H.n} (C : H.B.CompatibleChart y) := C.position H.B.base_regular

end IntegralFrame

variable (A I)

/-- The integral Jordan criterion is independent of the chosen decomposition
of the endoscopic argument. -/
theorem integralFrame_iff : Nonempty (A.IntegralFrame I) ↔
    IntegralJordanMatch (P := P.divideAt j A.W.volume A.W.volume_pos) (A.J.originChart A.K) A.q := by
  refine ⟨fun ⟨H⟩ => H.match_unit, ?_⟩
  rintro ⟨δ, hδ, η₁, hk, u, hu⟩
  obtain ⟨x, hx⟩ := (A.L.rowEquiv A.q A.pin A.row).surjective ⟨δ, hδ⟩
  have he : (A.L.rowEquiv A.q A.pin A.row x).val = δ := congrArg Subtype.val hx
  rw [A.L.rowEquiv_val A.q A.pin A.row] at he
  rw [← he] at hu
  obtain ⟨Q, hQ⟩ := x.property
  obtain ⟨K⟩ := A.L.family_at A.q A.pin A.row A.norms I x Q hQ
  have decomp := pinnedDecomposition A.T _ (corootCorrection A.T A.J.coroot) A.K
  have := decomp.topological
  have := decomp.separated
  obtain ⟨pos⟩ := (A.J.position A.K).1
  obtain ⟨i⟩ := survivor_of_jordan (A.L.frames A.pin).model (A.L.leviPoint A.q A.pin x)
    (A.D.bounds_of_norms A.T A.norms).1 pos (A.L.leviPoint_spec A.q A.pin x).1 hQ K.pairs hu hk
  obtain ⟨R⟩ := K.exists_descent i A.norms
  obtain ⟨B⟩ := R.exists_covers
  exact ⟨⟨x, Q, K, i, R, B⟩⟩

theorem integralFrame_of_matching {Z : A.L.PositionedDiagram A.q I} (S : Z.Matching A.pin) :
    Nonempty (A.IntegralFrame I) :=
  (A.integralFrame_iff I).mpr S.descent.covered.matching.twists.integralJordanMatch

variable (p : DiagramOriginalPosition A.T) (hf : DiagramPinnedFormStatement)
  (hs : DiagramTwistedSupportStatement)
  {s : (p.original A.J.action).datum.Y →+ Additive ℂˣ}
  (he : (p.original A.J.action).ReferenceEndoscopy s)
  (hr : (p.original A.J.action).AmbientRegular A.point)
  (T : RegularDiagramFibre A.C.O A.point)

include hf hs he hr T in
theorem integralFrame_of_support (h : A.Supported) :
    Nonempty (A.L.MatchingDescent A.q A.pin p I) ∧ Nonempty (A.IntegralFrame I) := by
  obtain ⟨Z⟩ := A.position h T I
  obtain ⟨R, -⟩ := A.L.descent_at_position A.q A.pin A.row A.norms p hf hs he hr Z T
  exact ⟨⟨R⟩, A.integralFrame_of_matching I R.matching⟩

end PinnedArgument
end Langlands.Endoscopy.Weighted.Unramified
