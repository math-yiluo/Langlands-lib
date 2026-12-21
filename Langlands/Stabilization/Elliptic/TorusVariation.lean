import Langlands.Stabilization.Elliptic.KottwitzGroup
import Langlands.Stabilization.Elliptic.AdelicTorusDuality

/-! # The torus cohomology classes annihilating the Kottwitz group -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.AlgebraicGeometry GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Global Endoscopy Endoscopy.LocalDuality
open scoped TensorProduct

open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (a : Choice F G)

/-- The image in the quotient coefficients of a cocycle in `T₁` which is a
coboundary in `T` over the geometric adeles. -/
def IsTorusVariation (y : TorusAdeleH1 F a.scTorus) : Prop :=
  let i := GroupScheme.affinePointsTarget a.scTorus.toGrp (CommGroupScheme.groupHom a.scToTorus)
    (CommAlgCat.of F (AlgebraicClosure F ⊗[F] Adeles F))
  let σact := TensorGaloisPoint.conjugate F (AlgebraicClosure F) (Adeles F)
  ∃ (t : OverAdeles F a.torus.toGrp)
    (b : Gal(AlgebraicClosure F/F) → OverAdeles F a.scTorus.toGrp)
    (z : TwistedConjugacy.Cocycle Gal(AlgebraicClosure F/F) (TorusAdeleQuotient F a.scTorus))
    (hz : IsLocallyConstant z.val),
    IsLocallyConstant b ∧ (∀ σ τ, b (σ * τ) = b σ * σact a.scTorus.toGrp σ (b τ)) ∧
    (∀ σ, i (b σ) = t * (σact a.torus.toGrp σ t)⁻¹) ∧
    (∀ σ, QuotientGroup.mk' (geometricDiagonal F a.scTorus.toGrp).range (b σ) = z.val σ) ∧
    lcClass z hz = y

/-- The annihilator computation in the proof of Kottwitz (1986), Theorem 6.6,
expressed using actual coboundaries in the centralizer torus. -/
def TorusVariationStatement : Prop :=
  GlobalTorusTateNakayamaStatement →
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (a : Choice F G), IsConnectedReductive G → IsSimplyConnected a.derived → IsEllipticTorus a →
    ∀ y : TorusAdeleH1 F a.scTorus, IsTorusVariation a y ↔
      ∀ κ : kottwitzGroup a, HasAdelicTorusValue F a.scTorus y κ.val 1

end Langlands.Stabilization.Elliptic
