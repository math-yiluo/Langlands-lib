import Langlands.Stabilization.Elliptic.KottwitzGroup
import Langlands.Stabilization.Elliptic.AdelicTorusDuality
import Langlands.Stabilization.Elliptic.AdelicFibre
import Langlands.GroupScheme.LocalGroupIso
import Langlands.GroupScheme.Reductive.QuasiSplit

/-! # The geometric torsor of the first obstruction for a regular elliptic element -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.Opposite
open GroupScheme GroupScheme.AlgebraicFundamentalGroup Global Endoscopy Endoscopy.LocalDuality
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))

/-- Coordinates for §6. The derived group itself is used as the simply connected group. -/
structure RegularDatum where
  G₀ : GroupScheme (Spec (CommRingCat.of F))
  a : Choice F G₀
  γ₀ : SectionPoints F G₀
  ψ : LocalGroupIso G₀ G ((algSpec (CommRingCat.of F)).obj
    (op (CommAlgCat.of F (AlgebraicClosure F))))
  D : GroupScheme (Spec (CommRingCat.of F))
  d : D ⟶ G

namespace RegularDatum

variable {F G} (r : RegularDatum F G)

local notation "K" => AlgebraicClosure F
local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "B" => (AlgebraicClosure F ⊗[F] Adeles F)

/-- A lift in the derived group of the discrepancy between `σψ` and `ψ`. -/
def IsDiscrepancy (σ : Γ) (h : Lie.AffinePoints r.D K) : Prop :=
  let u := r.D.affinePointsTarget r.d (CommAlgCat.of F K) h
  ∀ x : Lie.AffinePoints r.G₀ K, Lie.affineMap G σ.toAlgHom (r.ψ.toFun (𝟙 _) x) =
    u * r.ψ.toFun (𝟙 _) (Lie.affineMap r.G₀ σ.toAlgHom x) * u⁻¹

/-- Strong regularity through the full scheme-theoretic centralizer, ellipticity,
and an inner twisting of the quasi-split form. -/
def IsRegularElliptic : Prop :=
  IsQuasiSplit r.G₀ ∧ IsConnectedReductive G ∧ IsSimplyConnected r.a.derived ∧
    IsDerivedSubgroup r.d ∧ IsSimplyConnected r.D ∧
    (r.G₀.pointCentralizer r.γ₀).IsRepresentedBy r.a.inclusion ∧ IsEllipticTorus r.a ∧
    ∀ σ, ∃ h, r.IsDiscrepancy σ h

/-- The image `ψ(γ₀)` over the algebraic closure. -/
def geometricPoint : Lie.AffinePoints G K :=
  r.ψ.toFun (𝟙 _) (extendSection F r.G₀ K r.γ₀)

/-- The stable class in which the obstruction is evaluated. -/
def geometricClass : GeometricClass F G := ConjClasses.mk r.geometricPoint

/-- Map the preimage torus into the inner form over the geometric adeles. -/
def transport : OverAdeles F r.a.scTorus.toGrp →* OverAdeles F G :=
  let incl := (algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom
    (Algebra.TensorProduct.includeLeft : K →ₐ[F] B)).op
  (r.ψ.toFun incl).toMonoidHom.comp (GroupScheme.affinePointsTarget r.a.scTorus.toGrp
    (CommGroupScheme.groupHom r.a.scToTorus ≫ r.a.inclusion) (CommAlgCat.of F B))

/-- Image of a derived group element over the geometric adeles. -/
def derivedImage : OverAdeles F r.D →* OverAdeles F G :=
  r.D.affinePointsTarget r.d (CommAlgCat.of F B)

/-- The chart of the torsor in §6.2 with the embedding fixed to `ψ` on the centralizer.
Its right action uses the inverse of the torus element. -/
def HasFirstClass (γA : AdelicGroupPoints F G) (y : TorusAdeleH1 F r.a.scTorus) : Prop :=
  ∃ (g : OverAdeles F r.D)
    (z : TwistedConjugacy.Cocycle Γ (TorusAdeleQuotient F r.a.scTorus))
    (hz : IsLocallyConstant z.val),
    r.derivedImage g * TensorGaloisPoint.extend F K (Adeles F) G γA * (r.derivedImage g)⁻¹ =
      geometricDiagonal F G r.geometricPoint ∧ lcClass z hz = y ∧
    ∀ σ, ∃ (h : Lie.AffinePoints r.D K) (t : OverAdeles F r.a.scTorus.toGrp),
      r.IsDiscrepancy σ h ∧
      r.transport t = r.derivedImage (g * (TensorGaloisPoint.conjugate F K (Adeles F) r.D σ g)⁻¹ *
        geometricDiagonal F r.D h) ∧
      QuotientGroup.mk' (geometricDiagonal F r.a.scTorus.toGrp).range t = z.val σ

/-- Intersection of the derived adelic orbit with the rational points. -/
def MeetsByDerived (γA : AdelicGroupPoints F G) : Prop :=
  ∃ (h : AdelicGroupPoints F r.D) (x : SectionPoints F G),
    let u := r.D.affinePointsTarget r.d (CommAlgCat.of F (Adeles F)) h
    u * γA * u⁻¹ = extendSection F G (Adeles F) x

end RegularDatum

/-- The underlying class of §§6.2–6.3, before applying the torus duality isomorphism. -/
def FirstObstructionStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (r : RegularDatum F G), r.IsRegularElliptic → ∀ γA : AdelicGroupPoints F G,
    fromAdeles F G (ConjClasses.mk γA) = fromClosure F G r.geometricClass →
    (∃! y, r.HasFirstClass γA y) ∧ (r.HasFirstClass γA 1 ↔ r.MeetsByDerived γA)

end Langlands.Stabilization.Elliptic
