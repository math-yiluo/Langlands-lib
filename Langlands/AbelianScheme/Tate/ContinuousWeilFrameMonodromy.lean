import Langlands.AbelianScheme.Tate.WeilFrameLevelMonodromy
import Langlands.Global.AdelesSecondCountable
import Langlands.Global.AdelesLocallyCompactProof
import Mathlib.Topology.Algebra.Group.OpenMapping

/-! # Continuity of Weil-frame monodromy in the adelic operator topology -/

universe u v w

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option quotPrecheck false

noncomputable section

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
  {Ω : Type u} [Field Ω] (s : Spec (.of Ω) ⟶ S)
  (σ : Langlands.Shimura.AlgebraInvolution ℚ D)
  (hPEL : RationalPELConditions σ ψ) [Nontrivial V]

local notation "Frame" => WeilAdelicFrame preservation composition unitCoherence
  associativity comparison symmetry stability hA geometryA MA evaluationA compatibility
  polarizationMap h i V ψ s
local notation "H" => ScalarExtensionSimilitudes D V (Global.FiniteAdeles ℚ) ψ
local notation "rightAction" => weilAdelicFrameRightAction preservation composition
  unitCoherence associativity comparison symmetry stability hA geometryA MA evaluationA
  compatibility polarizationMap h i V ψ s
local notation "coord" => weilAdelicFrameSourceEquiv preservation composition
  unitCoherence associativity comparison symmetry stability hA geometryA MA evaluationA
  compatibility polarizationMap h i V ψ s σ hPEL

variable (hs : ∀ Y : Cover S, Finite (Fiber s Y))
  (htor : TorsionFiniteEtaleStatement.{u})
  (hu : ∀ n : Index (fun _ => True), IsUnit (n.val : Γ(S, ⊤)))
  [hμfin : ∀ n : Index (fun _ => True), IsFinite (mu S n.val).X.hom]
  [hμet : ∀ n : Index (fun _ => True), Etale (mu S n.val).X.hom]

local notation "Gamma" => FundamentalGroup s hs
local notation "monodromyAction" => weilAdelicFrameMonodromyAction preservation
  composition unitCoherence associativity comparison symmetry stability compatibility
  rationalWeilGeometricTransport hA geometryA MA evaluationA polarizationMap h i V ψ s hs
  htor hu (hμfin := hμfin) (hμet := hμet)
local notation "actionsComm" => weilAdelicFrameActionsComm preservation composition
  unitCoherence associativity comparison symmetry stability compatibility
  rationalWeilGeometricTransport hA geometryA MA evaluationA polarizationMap h i V ψ s hs
  htor hu (hμfin := hμfin) (hμet := hμet)

attribute [local instance] rationalTopology

local notation "Af" => Global.FiniteAdeles ℚ
local notation "HP" => ScalarExtensionSimilitudePoints D V Af ψ
local notation "Source" => Af ⊗[ℚ] V
local notation "Target" => RationalFull A (Over.mk s)
local notation "rho" => weilAdelicFrameCoordinateMonodromy preservation composition
  unitCoherence associativity comparison symmetry stability compatibility hA geometryA MA
  evaluationA polarizationMap h i V ψ s σ hPEL hs htor hu

private theorem scalarExtension_sigmaCompact [Module.Finite ℚ V] :
    letI : TopologicalSpace Source := moduleTopology Af Source
    SigmaCompactSpace Source := by
  let : TopologicalSpace Source := moduleTopology Af Source
  let : LocallyCompactSpace Af := Global.finiteAdeles_locallyCompactSpace ℚ
  let : SecondCountableTopology Af := Global.finiteAdeles_secondCountableTopology ℚ
  let : ContinuousAdd Source := IsModuleTopology.toContinuousAdd Af Source
  let b := ((Module.finBasis ℚ V).baseChange Af).equivFun
  have hc : Continuous b.symm := IsModuleTopology.continuous_of_linearMap b.symm.toLinearMap
  apply isSigmaCompact_univ_iff.mp
  simpa only [b.symm.surjective.range_eq] using isSigmaCompact_range hc

/-- An actual adelic Weil frame is a homeomorphism from the scalar extension
with its module topology to the full rational Tate module. -/
def weilAdelicFrameHomeomorph [Module.Finite ℚ V] (eta : Frame) :
    letI : TopologicalSpace Source := moduleTopology Af Source
    Source ≃ₜ Target := by
  let : TopologicalSpace Source := moduleTopology Af Source
  let : SigmaCompactSpace Source := scalarExtension_sigmaCompact V
  let : IsTopologicalAddGroup Source := IsModuleTopology.isTopologicalAddGroup Af Source
  let : IsTopologicalAddGroup Target := rationalFull_topologicalAddGroup A (Over.mk s)
  let : T2Space Target := rationalFull_t2Space A (Over.mk s)
  let : LocallyCompactSpace Target := rationalFull_locallyCompactSpace A s hs htor hu
  let : Module Af Target := GroupScheme.Tate.finiteAdeleModule A.toGrp (Over.mk s) (fun _ => True) h
  let f : Source →+ Target := (weilAdelicFrameScalarLinear preservation composition
    unitCoherence associativity comparison symmetry stability compatibility hA geometryA MA
    evaluationA polarizationMap h i V ψ s eta).toAddMonoidHom
  have hf : Continuous f := continuous_weilAdelicFrame preservation composition
    unitCoherence associativity comparison symmetry stability compatibility hA geometryA MA
    evaluationA polarizationMap h i V ψ s eta
  let e : Source ≃ Target := eta.1.toEquiv
  exact ⟨e, hf, e.continuous_symm_iff.mpr (f.isOpenMap_of_sigmaCompact e.surjective hf)⟩

/-- The monodromy in source coordinates is continuous for every actual frame. -/
theorem continuous_weilAdelicFrameCoordinateMonodromy (eta : Frame) :
    Continuous (fun g : Gamma => (show HP from rho eta g)) := by
  let : Module.Finite ℚ V := hPEL.finite_module
  let : TopologicalSpace Source := moduleTopology Af Source
  let : MulAction Gamma Frame := monodromyAction
  let e : Source ≃ₜ Target := weilAdelicFrameHomeomorph preservation composition unitCoherence
    associativity comparison symmetry stability compatibility hA geometryA MA evaluationA
    polarizationMap h i V ψ s hs htor hu eta
  let r (g : Gamma) : HP := rho eta g
  have hforward (x : Source) : Continuous (fun g : Gamma => (r g).val.1 x) := by
    have hc := (continuous_rationalFullMonodromy A s hs htor hu).comp
      (continuous_id.prodMk (continuous_const (y := eta.1 x)))
    have he : Continuous (fun g : Gamma => e.symm (rationalFullMonodromy s hs htor A hu g (eta.1 x))) :=
      e.continuous_invFun.comp hc
    apply he.congr
    intro g
    have hcoord : coord eta (rho eta g) = g • eta :=
      weilAdelicFrameCoordinateMonodromy_spec preservation composition unitCoherence
        associativity comparison symmetry stability compatibility hA geometryA MA evaluationA
        polarizationMap h i V ψ s σ hPEL hs htor hu eta g
    have hx : eta.1 ((r g).val.1 x) = rationalFullMonodromy s hs htor A hu g (eta.1 x) :=
      congrArg (fun f : Frame => f.1 x) hcoord
    exact e.symm_apply_eq.mpr hx.symm
  have hInv (g : Gamma) : r g⁻¹ = (r g)⁻¹ := map_inv (rho eta) g
  have hinverse (x : Source) : Continuous (fun g : Gamma => (r g).val.1.symm x) := by
    apply ((hforward x).comp continuous_inv).congr
    intro g
    exact congrArg (fun k : HP => k.val.1 x) (hInv g)
  obtain ⟨x, y, hxy⟩ := hPEL.baseChange_attains_one Af
  let m : HP →* Afˣ := ScalarExtensionSimilitudePoints.multiplier
  have hbil : Continuous (fun p : Source × Source => ψ.baseChange Af p.1 p.2) :=
    IsModuleTopology.continuous_bilinear_of_finite_left (ψ.baseChange Af)
  have hm : Continuous (fun g : Gamma => (m (r g) : Af)) := by
    apply (hbil.comp ((hforward x).prodMk (hforward y))).congr
    intro g
    have he : ψ.baseChange Af ((r g).val.1 x) ((r g).val.1 y) = (m (r g) : Af) * ψ.baseChange Af x y :=
      (r g).property x y
    exact he.trans (by rw [hxy, mul_one])
  apply ScalarExtensionSimilitudePoints.continuous_iff.mpr
  refine ⟨hforward, hinverse, Units.continuous_iff.mpr ⟨hm, ?_⟩⟩
  apply (hm.comp continuous_inv).congr
  intro g
  exact congrArg (fun u : Afˣ => (u : Af)) ((congrArg m (hInv g)).trans (map_inv m (r g)))

include σ hPEL in
/-- At every compact open level, the action on raw orbits has open stabilizers. -/
theorem weilAdelicFrameOrbit_stabilizer_isOpen (K : FiniteAdelicScalarExtensionLevel D V ψ) :
    letI : MulAction Hᵐᵒᵖ Frame := rightAction
    letI : MulAction Gamma Frame := monodromyAction
    letI : SMulCommClass Gamma Hᵐᵒᵖ Frame := actionsComm
    ∀ q : RightOrbit Frame K.toSubgroup, IsOpen (MulAction.stabilizer Gamma q : Set Gamma) := by
  let : MulAction Hᵐᵒᵖ Frame := rightAction
  let : MulAction Gamma Frame := monodromyAction
  let : SMulCommClass Gamma Hᵐᵒᵖ Frame := actionsComm
  intro q
  obtain ⟨eta, rfl⟩ := Quotient.exists_rep q
  have he : (MulAction.stabilizer Gamma (RightOrbit.mk K.toSubgroup eta) : Set Gamma) =
      (fun g : Gamma => (show HP from rho eta g)) ⁻¹' (K.subgroup : Set HP) := by
    ext g
    change g • RightOrbit.mk K.toSubgroup eta = RightOrbit.mk K.toSubgroup eta ↔ rho eta g ∈ K.toSubgroup
    have hk := weilAdelicFrameSourceOrbit_stabilizer_iff preservation composition unitCoherence
      associativity comparison symmetry stability compatibility hA geometryA MA evaluationA
      polarizationMap h i V ψ s σ hPEL hs htor hu eta K.toSubgroup g 1
    simpa only [weilAdelicFrameSourceEquiv_one, inv_one, one_mul, mul_one] using hk
  change IsOpen (MulAction.stabilizer Gamma (RightOrbit.mk K.toSubgroup eta) : Set Gamma)
  apply (congrArg IsOpen he).mpr
  exact K.openSubgroup.isOpen.preimage
    (continuous_weilAdelicFrameCoordinateMonodromy preservation composition unitCoherence
      associativity comparison symmetry stability compatibility hA geometryA MA evaluationA
      polarizationMap h i V ψ s σ hPEL hs htor hu eta)

end Langlands.AbelianScheme.Tate
