import Langlands.Endoscopy.TwistedTransferFactor.SourceParameter

/-! # The stable source pairing and the rational character

The quantifier in `SourcePairingStatement` ranges over geometric data with the
torus correspondence. The cochain `aPrime` represents the central
parameter of such a datum. The separate normalization test requires a torus and a comparison of
pairings on complexes.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme AlgebraicFundamentalGroup SimultaneousTransfer TransferFactor Principal
open LocalDuality CentreLattice CentralPairing

universe u
attribute [local instance] pointsTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- The change of the corrected product from a change of the third term alone. -/
def Convention.thirdMultiplier (n : Convention) (a : ℂˣ) : ℂˣ :=
  match n with
  | .prime => a⁻¹
  | .renormalized => a

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} {p : rationalPoints G}

local notation "K" => AlgebraicClosure F

namespace SourceTorus

variable (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)

abbrev torusPointsComplex := TorusComplex.points
  (MulDistribMulAction.toMulAut (GaloisSide F) (BarPoints T.toGrp))

abbrev torusDualComplex := TorusComplex.parameters
  (Γ := WeilSide F) (A' := Points (fundamentalGroup F T.toGrp K
    hT.isConnectedReductive_of_fieldSplitting))
  (onDual (weilProjection F) (fundamentalGroupGalois F T.toGrp K
    hT.isConnectedReductive_of_fieldSplitting))

/-- Comparison through a common pair of complexes above a z-extension. The two
maps on geometric cycles realize the projection to the group and the torus map.
The pullbacks of the two parameters agree up to a total boundary. -/
structure TorusTest (B : SourceTorus α p) (P : B.abelian.Pairing B.dualAbelian)
    (L : TorusPairingFamily F K (WeilSide F))
    (a : Cochain K (WeilSide F) B.A.isCover.isConnectedReductive) where
  z : ZExtension G
  quotient : z.H ⟶ T.toGrp
  b : Cochain K (WeilSide F) hT.isConnectedReductive_of_fieldSplitting
  parameter : Cocycle (weilProjection F) hT.isConnectedReductive_of_fieldSplitting b
  agrees : restrict z.isZExtension.source_reductive hT.isConnectedReductive_of_fieldSplitting
    quotient b = restrict z.isZExtension.source_reductive B.A.isCover.isConnectedReductive z.p a
  U : Type u
  V : Type u
  Vdual : Type u
  Udual : Type u
  [gU : CommGroup U]
  [gV : CommGroup V]
  [gVdual : CommGroup Vdual]
  [gUdual : CommGroup Udual]
  X : TorusComplex (GaloisSide F) U V
  Y : TorusComplex (WeilSide F) Vdual Udual
  upstairs : X.Pairing Y
  down : X.Map B.abelian
  toTorus : X.Map (torusPointsComplex T)
  fromGroup : B.dualAbelian.Map Y
  fromTorus : (torusDualComplex T hT).Map Y
  toral : (torusPointsComplex T).Pairing (torusDualComplex T hT)
  naturalGroup : TorusComplex.Natural down fromGroup upstairs P
  naturalTorus : TorusComplex.Natural toTorus fromTorus upstairs toral
  dualCycle : (torusDualComplex T hT).IsCycle (b, 1)
  boundary : ∃ v, fromGroup.push (B.central ∘ a, 1) = fromTorus.push (b, 1) * Y.boundary v
  lift : ∀ h : rationalPoints z.H, ∃ x, X.IsCycle x ∧ B.IsAb (rationalPoints.map z.p h)
    (down.push x) ∧ toTorus.push x = (1, barPoint (rationalPoints.map quotient h))
  classical : ∀ t : rationalPoints T.toGrp,
    toral.pair (1, barPoint t) (b, 1) = torus L hT b t

variable (B : SourceTorus α p)

/-- A single torus test suffices to fix the normalization at `a`. -/
def Tested (P : B.abelian.Pairing B.dualAbelian) (L : TorusPairingFamily F K (WeilSide F))
    (a : Cochain K (WeilSide F) B.A.isCover.isConnectedReductive) : Prop :=
  ∃ T hT, Nonempty (TorusTest T hT B P L a)

end SourceTorus

variable [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {N : NormData α θ} {E : Auxiliary θ φ}

/-- The representative from the endoscopic commutator relation in the intrinsic dual centre. -/
def GeometricDatum.aPrime (M : GeometricDatum N E) : Cochain K (WeilSide F) M.reductive :=
  Classical.epsilon (Represents M.centre M.datum.cocycle)

/-- Independence on geometric representatives and evaluation at rational conjugators. -/
def SourcePairingStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J}
    {N : NormData α θ} {E : Auxiliary θ φ} (M : GeometricDatum N E),
    Represents M.centre M.datum.cocycle M.aPrime ∧ Continuous M.aPrime ∧
    (∀ n, Corresponds (weilProjection F) M.pairing n M.reductive M.aPrime (M.omega n)) ∧
    ∀ {p : rationalPoints G} (B : SourceTorus α p) (Q : B.twisted.Pairing B.dualTwisted)
      s b, B.Compatible M.aPrime s b → B.dualTwisted.regular b →
      B.dualTwisted.IsCycle (B.kappa s b) ∧
      (∀ q z z', B.IsInv q z → B.IsInv q z' →
        Q.pair z (B.kappa s b) = Q.pair z' (B.kappa s b)) ∧
      ∀ (P : B.abelian.Pairing B.dualAbelian), TorusComplex.Natural B.project B.pullback P Q →
        B.Tested P M.pairing M.aPrime → ∀ h z,
          B.IsInv ((rationalTwist α).conj h p) z →
          ∀ n : Convention, n.thirdMultiplier (Q.pair z (B.kappa s b)) = M.omega n h

end Langlands.Endoscopy.TwistedTransferFactor
