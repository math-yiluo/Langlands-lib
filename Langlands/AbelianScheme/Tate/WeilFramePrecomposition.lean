import Langlands.AbelianScheme.Tate.WeilAdelicLevelTransport
import Langlands.AbelianScheme.Tate.WeilFrameBaseChangeCoherence
import Langlands.AlgebraicGeometry.FiniteEtale.PointPrecompositionAut

/-! # Frame transport along a field automorphism fixing the point -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w

namespace Langlands.AbelianScheme.Tate

open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules Langlands.SchemeModule
open Langlands.AlgebraicGeometry.FiniteEtale
open Langlands.GroupScheme Langlands.Shimura.PEL
open GroupScheme.Tate (Index)

variable (preservation : pullbackTensorComparisonIsIsoStatement.{u})
  (composition : PullbackTensorCompositionStatement.{u})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{u})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{u})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{u})
  (symmetry : PullbackTensorSymmetryStatement.{u})
  (stability : PicardZeroPullbackStatement.{u})
  (compatibility : RelativeFiniteWeilTransitionStatement.{u})
  (geometricCompatibility : RationalWeilGeometricTransportStatement.{u})
  {S : Scheme.{u}} [QuasiSeparatedSpace S] {A : AbelianScheme S}
  (hA : HasDualScheme A) (geometryA : DualSchemeGeometry A hA)
  (MA : LineBundle ((relativeSpace A.X.hom).obj (dualScheme A hA)))
  (evaluationA : tensorObj (poincareFamily A hA).obj.carrier MA.obj ≅
    structureSheaf ((relativeSpace A.X.hom).obj (dualScheme A hA)))
  (polarizationMap : A ⟶ dualAbelianSchemeFromEvaluation A hA geometryA preservation MA
    evaluationA stability composition unitCoherence associativity comparison symmetry)
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  {D : Type v} [Ring D] [Algebra ℚ D] (i : D →ₐ[ℚ] Rationalization.End A)
  (V : Type w) [AddCommGroup V] [Module ℚ V] [Module D V] [IsScalarTower ℚ D V]
  (ψ : LinearMap.BilinForm ℚ V)
  (htor : TorsionFiniteEtaleStatement.{u})
  (hu : ∀ n : Index (fun _ => True), IsUnit (n.val : Γ(S, ⊤)))
  [hμfin : ∀ n : Index (fun _ => True), IsFinite (mu S n.val).X.hom]
  [hμet : ∀ n : Index (fun _ => True), Etale (mu S n.val).X.hom]
  {Ω : Type u} [Field Ω] {s t : Spec (.of Ω) ⟶ S}
  {hs : ∀ Y : Cover S, Finite (Fiber s Y)} {ht : ∀ Y : Cover S, Finite (Fiber t Y)}

local notation "Frame" => WeilAdelicFrame preservation composition unitCoherence
  associativity comparison symmetry stability hA geometryA MA evaluationA compatibility
  polarizationMap h i V ψ
local notation "pointEq" => weilAdelicFramePointEq preservation composition unitCoherence
  associativity comparison symmetry stability hA geometryA MA evaluationA compatibility
  polarizationMap h i V ψ
local notation "frameTransport" => weilAdelicFrameTransport preservation composition
  unitCoherence associativity comparison symmetry stability compatibility geometricCompatibility
  hA geometryA MA evaluationA polarizationMap h i V ψ htor hu
local notation "monodromy" => weilAdelicFrameMonodromyAction preservation composition
  unitCoherence associativity comparison symmetry stability compatibility geometricCompatibility
  hA geometryA MA evaluationA polarizationMap h i V ψ

/-- Path transport followed by identification of the endpoints is the action of
the loop which precomposes lifts by the underlying inverse point isomorphism. -/
theorem weilAdelicFramePointEq_transport_precomposition
    {g : Spec (.of Ω) ≅ Spec (.of Ω)} (hg : g.hom ≫ s = s) (hts : t = s)
    (e : Over.mk s ≅ Over.mk t) (he : e.inv.left = g.hom) (eta : Frame s) :
    letI := monodromy s hs htor hu (hμfin := hμfin) (hμet := hμet)
    pointEq hts (frameTransport (fiberFunctorPointIso (hs := hs) (ht := ht) e) eta) =
      (pointPrecompositionAut (hs := hs) hg) • eta := by
  let := monodromy s hs htor hu (hμfin := hμfin) (hμet := hμet)
  subst t
  rw [fiberFunctorPointIso_eq_pointPrecompositionAut hg e he]
  apply Subtype.ext
  ext x
  change (frameTransport (pointPrecompositionAut (hs := hs) hg).asIso eta).1 x = _
  rw [weilAdelicFrameTransport_apply, rationalTransport_aut]
  rfl

end Langlands.AbelianScheme.Tate
