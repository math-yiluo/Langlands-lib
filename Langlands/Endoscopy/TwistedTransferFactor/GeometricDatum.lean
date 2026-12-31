import Langlands.Endoscopy.TwistedTransferFactor.DualChart
import Langlands.Endoscopy.TwistedTransferFactor.Lambda
import Langlands.Endoscopy.TwistedTransferFactor.Raw

/-! # Matrix data, z-pairs and characters over a local field -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme SimultaneousTransfer Parameter Generic Data TransferFactor CentralPairing

universe u

variable {F : Type u} [Field F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J}

/-- Use the very same projection and central kernel for the auxiliary space and the z-pair. -/
def auxiliaryZExtension (E : Auxiliary θ φ) (h : HasSimplyConnectedDerivedGroup J) : ZExtension H where
  Z := E.C
  H := J
  i := E.i
  p := E.π
  isZExtension := ⟨E.induced, E.closed, E.central, E.quotient,
    E.upstairs.isConnectedReductive, E.downstairs.isConnectedReductive, h⟩

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] (N : NormData α θ) (E : Auxiliary θ φ)

/-- Projection of the local Weil group used in the pairing complexes. -/
abbrev weilProjection (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : WeilSide F →* GaloisSide F :=
  (Weil.Local.SepClosed.localProjection F (AlgebraicClosure F)).toMonoidHom

/-- Local data for the two characters and the dual coordinates of a norm chart. -/
structure GeometricDatum where
  reductive : IsConnectedReductive G
  finiteOrder : FiniteGeometricOuterOrder α
  L : TwistedMatrixLGroup (WeilSide F)
  a : WeilSide F → ComplexGL L.n
  datum : EndoscopicDatum L a
  chart : DualChart N.chart datum
  centre : CentreChart (weilProjection F) reductive L
  simplyConnected : HasSimplyConnectedDerivedGroup J
  target : MatrixLGroup (WeilSide F)
  dual : ZPair.DualRealization datum (AlgebraicClosure F) (auxiliaryZExtension E simplyConnected) target
  closed : IsClosed (target.dual : Set (ComplexGL target.n))
  action : ZPair.RespectsGalois dual (weilProjection F)
  zPair : ZPair.Hom dual
  art : Subgroup (WeilSide F) → WeilSide F → (AlgebraicClosure F)ˣ
  pairing : TorusPairingFamily F (AlgebraicClosure F) (WeilSide F)
  correspondence : Toral.IsTorusCorrespondence F (AlgebraicClosure F) (weilProjection F) art pairing

namespace GeometricDatum

variable {N E} (M : GeometricDatum N E)

/-- The twisting character of the source in the given normalization. -/
def omega (n : Convention) : rationalPoints G →* ℂˣ :=
  Classical.epsilon (Omega M.pairing n M.centre M.a)

/-- The auxiliary character of the actual kernel used in `E`. -/
abbrev lambda (n : Convention) : rationalPoints E.C.toGrp →* ℂˣ :=
  M.zPair.lambdaH M.pairing n

/-- Multiplier for central translation upstairs and twisted conjugation of the source. -/
def multiplier (n : Convention) (c : rationalPoints E.C.toGrp) (x : rationalPoints G) : ℂˣ :=
  (M.lambda n c)⁻¹ * M.omega n x

end GeometricDatum

/-- Characterization by the two central parameters, inversion on switching conventions,
and the change of the multiplier on replacing the z-pair embedding. -/
def GeometricDatumStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J}
    {N : NormData α θ} {E : Auxiliary θ φ} (M : GeometricDatum N E),
    (∀ n ω χ, (Omega M.pairing n M.centre M.datum.cocycle ω ∧
      Corresponds (weilProjection F) M.pairing n E.induced.isTorus.isConnectedReductive_of_fieldSplitting
        M.zPair.parameter χ) ↔ ω = M.omega n ∧ χ = M.lambda n) ∧
    M.omega .renormalized = (M.omega .prime)⁻¹ ∧
    M.lambda .renormalized = (M.lambda .prime)⁻¹ ∧
    (∀ c x, M.multiplier .renormalized c x = (M.multiplier .prime c x)⁻¹) ∧
    ∀ g : ZPair.Hom M.dual, ∃! ν, ZPair.IsTwist M.zPair g ν ∧
      ∀ n, ∃! ψ, Corresponds (weilProjection F) M.pairing n E.upstairs.isConnectedReductive ν ψ ∧
        ∀ c x, ({ M with zPair := g } : GeometricDatum N E).multiplier n c x =
          (ψ (E.includeCenter c))⁻¹ * M.multiplier n c x

end Langlands.Endoscopy.TwistedTransferFactor
