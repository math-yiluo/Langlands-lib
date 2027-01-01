import Langlands.Stabilization.Local.Archimedean.RealEndoscopicJump
import Langlands.Stabilization.Local.Archimedean.RealLocalDefect

/-! # The real wall theorems on the orbital functions of the local defect -/

noncomputable section
set_option autoImplicit false
open Filter Langlands.Endoscopy.SimultaneousTransfer
open scoped Topology ContDiff
namespace Langlands.Stabilization.Local.Archimedean

universe w r k l p z x b y u a j t v i
namespace RealKData
variable {A C : Tests.{0,0}} {W : Type k} [Group W] [TopologicalSpace W]
  {D : RealKData.{w,r,k,l,p,z,x,b,y,u,a,j,t} A C W} {Z : Type v} {p : D.K}

namespace Torus
variable {T : D.Torus Z p} (B : T.Arrangement)

/-- The ordinary and endoscopic charts at each simple wall, with equality
at the larger Levi on the punctured split and compact charts. -/
def Arrangement.WallData : Prop :=
  ∀ f, ∀ R ∈ B.walls, ∃ (s t : Set T.Space) (L L' K K' : T.Space → ℂ) (J : ArthurWall T.n),
    IsOpen s ∧ IsOpen t ∧ (∀ᶠ r in 𝓝[≠] (0 : ℝ), R.line r ∈ s) ∧
    (∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r • R.Hc ∈ t) ∧
    J.Boundary R ∧ J.Normalization R (T.ordinary f) L K ∧
    EndoscopicWall.Data R (T.endoscopic f) L' K' ∧
    ContDiffOn ℝ ∞ (R.modified (T.ordinary f) L) s ∧
    ContDiffOn ℝ ∞ (R.modified (T.endoscopic f) L') s ∧
    Set.EqOn L' L s ∧ Set.EqOn K' K t

def Arrangement.ChartInputs (act : Z → Module.End ℂ C.Q) : Prop :=
  T.Equations act ∧ B.Growth ∧ (∀ f, B.OffWalls (T.difference f)) ∧ B.WallData ∧ B.Patching

end Torus

/-- Replace the two jump hypotheses of the elliptic part of an atlas by
the local data from IX.4. -/
def Atlas.ChartInputs (H : D.Atlas Z p) (S : D.Locus) (pt : S.ss p)
    (act : Z → Module.End ℂ C.Q) : Prop :=
  H.Covers S pt ∧ H.Reconstruction S ∧
  (∀ f, H.Covariant (fun i => (H.T i).ordinary f)) ∧
  (∀ f, H.Covariant (fun i => (H.T i).endoscopic f)) ∧
  (∀ i ∉ H.elliptic, (H.T i).Descent) ∧ ∀ i, ∀ hi : i ∈ H.elliptic, (H.B i hi).ChartInputs act

end RealKData

/-- From the two wall calculations to matching derivatives, signed local
extension, and the cuspidal representatives in IX.8.2. -/
def RealWallDefectStatement : Prop :=
  RealOrdinaryJumpStatement → RealWallAverageStatement → RealWallCalculusStatement →
  RealStableJumpStatement → RealWallInversionStatement → RealWallFactorsStatement →
  RealWallIndicesStatement → RealEndoscopicJumpStatement → RealJumpCancellationStatement →
  ∀ {A C : Tests.{0,0}} {W : Type k} [Group W] [TopologicalSpace W]
    (D : RealKData.{w,r,k,l,p,z,x,b,y,u,a,j,t} A C W) {Z : Type v},
    (∀ p (T : D.Torus Z p) (B : T.Arrangement), B.WallData → B.Jumps ∧
      ∀ f, ∀ R ∈ B.walls, R.Matches (T.difference f)) ∧
    (RealEpsilonCenterStatement.{w,r,k,l,p,z,x,b,y,u,a,j,t,v} →
    DefectDerivativeBoundStatement.{v,0} → RealLocalDefectStatement.{w,r,k,l,p,z,x,b,y,u,a,j,t,v,i} →
    ∀ act : Z → Module.End ℂ C.Q,
      (∀ p (T : D.Torus Z p) (B : T.Arrangement), B.ChartInputs act →
        ∀ f, B.Extends (T.difference f) 0) ∧
      ∀ S : D.Locus, (∀ p (pt : S.ss p),
        ∃ H : RealKData.Atlas.{w,r,k,l,p,z,x,b,y,u,a,j,t,v,i} D Z p, H.ChartInputs S pt act) →
        S.LocalRepresentatives)

end Langlands.Stabilization.Local.Archimedean
