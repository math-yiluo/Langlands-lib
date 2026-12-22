import Langlands.Endoscopy.Weighted.DiagramTwistedPoint
import Langlands.Endoscopy.Weighted.CorootCorrection

/-! # Diagram coordinates of a twisted hyperspecial origin -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme GroupScheme.GaloisPointComparison LocalGalois.Separable

universe u v w

attribute [local instance] twistedLeviTopology

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

/-- The endoscopic quotient carries points of the ambient center in
the reference torus into the endoscopic center. -/
def DiagramReference.MapsCenter (D : DiagramReference F)
    {G : GroupScheme (Spec (CommRingCat.of F))} (m : D.G ⟶ G) : Prop :=
  ∀ z, affinePointsTarget D.T.toGrp (D.t ≫ m) 𝔸 z ∈ Subgroup.center (G.affinePoints 𝔸) →
    affinePointsTarget D.U.toGrp D.u 𝔸 (diagramExtensionPoints D.ξ z) ∈
      Subgroup.center (D.H.affinePoints 𝔸)

/-- Recover the cocycle and origin of the geometric diagram chart from
the integral pinning correction on a twisted Levi model. The rational
coset and the unit test are computed in these coordinates. -/
def DiagramPinnedOriginStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B}
    {m : D.G ⟶ G} (T : TwistedLeviModel B U m),
    IsCorootCorrection T → D.M = T.levi → D.MapsCenter m →
    m ≫ T.pinning.θ.asIso.hom = D.θ.asIso.hom ≫ m →
    let L := inertiaFixedField F
    let b := baseMap F L
    (∃ e : (CommGroupScheme.baseChange b).obj D.T ≅ T.pinning.pin.torus,
      CommGroupScheme.groupHom e.hom ≫ T.pinning.inLevi = (GroupScheme.baseChange b).map D.t) →
    let A := CommAlgCat.of F (SeparableClosure F)
    let i := affinePointsTarget D.T.toGrp D.t A
    let r := twistRationalMap F D.G
    let t₀ := G.affinePointMap (CommAlgCat.ofHom (inertiaFixedField F).val)
      (baseChangeCoeffEquiv F L G (rationalPoints.map T.pinning.pin.inclusion T.pinning.t))
    ∀ {Y : Type w} (C : TwistedSpace (D.G.affinePoints A) Y) (o : Y),
    (C.ad o).toMonoidHom = D.G.affinePointsTarget T.δM.hom A →
    ∃ t ∈ unramifiedUnit D.Q, D.G.affinePointsTarget m A (i t) = t₀ ∧
      ∃ (Z : DiagramCentralCocycle D) (O : DiagramOrigin Z C),
        (∀ σ : SeparableClosure F ≃ₐ[F] SeparableClosure F, Z.z.val σ = t * (σ • t)⁻¹) ∧
        O.δ = C.left (i t) o ∧ O.x = (i t)⁻¹ ∧ O.originAut.asIso = T.δM ∧
        (∀ y, Z.Rational ((C.chart O.δ).symm y) ↔ y ∈ twistedCoset C r.range o) ∧
        ∀ a : rationalPoints D.G,
          (B.left (rationalPoints.map m a) U.origin ∈ twistedCoset B U.K U.origin ↔
            (C.chart O.δ).symm (C.left (r a) o) ∈ unramifiedUnit D.M)


end Langlands.Endoscopy.Weighted
