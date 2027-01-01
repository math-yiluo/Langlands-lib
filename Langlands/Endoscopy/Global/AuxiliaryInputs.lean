import Langlands.Endoscopy.Global.AuxiliaryExistence
import Langlands.Endoscopy.Global.AuxiliaryFamilyConstruction
import Langlands.Endoscopy.Global.UnramifiedZExtensionProof
import Langlands.Endoscopy.Global.ZExtensionUnramifiedProof
import Langlands.Endoscopy.Global.FundamentalGroupInertiaProof
import Langlands.Endoscopy.Global.ZDualProof
import Langlands.Endoscopy.TwistedTransferFactor.ZPairGlobalSplittingProof
import Langlands.Endoscopy.TwistedTransferFactor.GlobalZPairLiftProof
import Langlands.Endoscopy.Rigid.Global.CompactIdeleImage

/-! # Existence of global auxiliary data with attached kernel character -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.GroupScheme Langlands.ClassFieldTheory.Global
open Langlands.Stabilization.Geometric Langlands.Stabilization.Elliptic
open Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.TwistedTransferFactor
open Langlands.Endoscopy.TwistedTransferFactor.CentreLattice

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Global

variable {F : Type} [Field F] [NumberField F] {S : Setting F}

section Weil

attribute [local instance] relativeIdeleClassAction FiniteGaloisLayer.galoisTopology

/-- The global Weil model is a subgroup of a product of relative Weil groups.
Each factor is Hausdorff in idèle-class and finite Galois coordinates. -/
theorem Setting.WeilModel.t2Space (W : S.WeilModel) : T2Space S.W := by
  have layer (K : FiniteGaloisIntermediateField F (AlgebraicClosure F)) :
      T2Space (RelativeWeilGroup W.classes F K) := by
    have : T2Space (IdeleClasses K) := Rigid.Global.LevelFirst.t2_ideleClasses K
    exact (NormalizedTwoCocycle.Extension.homeomorphProd
      (ClassExtension.representative (W.classes F K))).symm.t2Space
  have : T2Space W.system.WeilGroup := inferInstanceAs (T2Space W.system.weilSubgroup)
  exact W.identify.symm.toHomeomorph.t2Space

end Weil

namespace Realization.AuxiliaryFamily

attribute [local instance] pointsTopology

/-- A splitting of the pinning subgroup gives an embedding after lifting the
cocycle for the induced centre. -/
theorem lifts_of_splitting (W : S.WeilModel)
    (D : S.Datum) (R : Realization D) (z : ZExtension R.group.G) (hq : IsQuasiSplit z.H) :
    ∃ (L : MatrixLGroup (Field.absoluteGaloisGroup F)) (m : DualModel F z.H L)
      (d : ZPair.DualRealization D.datum (AlgebraicClosure F) z
        (L.weilPullback S.projection.toMonoidHom)),
      Compatible (R := R) m d ∧ ZPair.RespectsGalois d S.projection.toMonoidHom ∧
      Nonempty (ZPair.Hom d) ∧ Nonempty (CentralDualProjection S.projection.toMonoidHom m z.i) := by
  have := W.t2Space
  obtain ⟨L, m, d, s, p, hs, he, hg, -, -, ht, ho, hp⟩ := zDual S D R z hq
  obtain ⟨a⟩ := zPairGlobalSplitting R z hq m s hs d he hg hp ho
  refine ⟨L, m, d, ht, hg, ?_, ⟨p⟩⟩
  obtain @⟨P, hu, hP, Γ, _, _, _, _, σ, hc, hσ, hπ, _, _, ha, halg, N, _, _, _, T⟩ := a
  apply hom_of_splitting (R := R) d P hu hP σ hc hσ ha N T
  intro _ _
  refine globalZPairLift F W.classes W.arithmetic W.restriction W.system W.identify σ hc hσ ?_ _ halg
  obtain ⟨π, heq⟩ := hπ
  refine ⟨π, fun w => ?_⟩
  rw [W.lies_over]
  exact DFunLike.congr_fun heq w

set_option maxHeartbeats 1000000 in
/-- A single auxiliary datum with its attached character works for every
exceptional set outside which the datum and the realized group are unramified. -/
theorem attached_of_family (family : ExistenceStatement (F := F)) :
    QuasiSplitAuxiliary.Attached.ExistenceStatement (F := F) := by
  intro S M pair hn D R
  obtain ⟨z, hk⟩ := unramifiedZExtension F R.group.G R.group.reductive R.quasiSplit
  have hq := zExtensionQuasiSplit F _ z R.quasiSplit
  obtain ⟨A, he, hg⟩ := family S D R z hq
  subst z
  obtain ⟨L, m, d, hd, hs, ⟨f⟩, ⟨p⟩⟩ :=
    lifts_of_splitting M D R A.z hq
  obtain ⟨B, hB, hu⟩ := realize A hq m d hd hs f p hn
  refine ⟨⟨B, hB⟩, ?_⟩
  intro V hD hG
  refine ⟨B, hB, ?_⟩
  intro v hv
  have hZ := hk v (hG v hv)
  have hH := (zExtensionUnramified F _ A.z v).mpr ⟨hG v hv, hZ⟩
  exact hu v (hg v hH hZ) (hD v hv)
    (fundamentalGroupInertia F A.z.H A.z.isZExtension.source_reductive v
      (S.G.localization (.inr v)).closure hH)

end Realization.AuxiliaryFamily

namespace Realization.QuasiSplitAuxiliary.Attached

/-- For a normalized global torus pairing, choose auxiliary data with the
attached character, including choices unramified outside a prescribed set. -/
theorem existence : ExistenceStatement (F := F) :=
  AuxiliaryFamily.attached_of_family (F := F) AuxiliaryFamily.existence

end Realization.QuasiSplitAuxiliary.Attached
end Langlands.Endoscopy.Global
