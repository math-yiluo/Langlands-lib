import Langlands.Ngo.Nonstandard.PairedWeylTwist
import Langlands.Ngo.Nonstandard.TorusHaar
import Langlands.Ngo.PointedTranslation

/-! # Changes of geometric pointings in the centralizer measure comparison -/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Langlands.GroupScheme
open Langlands.Endoscopy.Nonstandard
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Nonstandard

universe u v i j y z

section Pointings

variable {A : BasedDatum.{i,u,y}} {B : BasedDatum.{j,u,z}}
  {R : Type u} [CommRing R] {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of R)}
  {D : Type v} [Group D] {ρ : EtaleRightTorsor S D} {a : D →* A.datum.Aut} {b : D →* B.datum.Aut}
  (M : ToralTwist f ρ a) (N : ToralTwist f ρ b)
  (g : M.space.bundle ≅ N.space.bundle) {Z : Over S}

/-- Keep the common frame and transport the lift by the Cartan comparison. -/
def mapPointing (t : M.Pointing Z) : N.Pointing Z := ⟨t.frame, t.lift ≫ g.hom⟩

/-- Transporting a lift in a commuting square transports its quotient point. -/
theorem mapPointing_cover (h : M.base.bundle ≅ N.base.bundle)
    (hsq : g.hom ≫ N.cover = M.cover ≫ h.hom) (t : M.Pointing Z) :
    (mapPointing M N g t).lift ≫ N.cover = (t.lift ≫ M.cover) ≫ h.hom := by
  simp only [mapPointing, Category.assoc, hsq]

attribute [local instance] finite_weylGroup

/-- Equivariance of the Cartan comparison transports simultaneous changes of choices. -/
theorem mapPointing_translate (W : M.Weyl) (V : N.Weyl)
    (e : A.datum.weylGroup ≃* B.datum.weylGroup) (p : W.group ≅ V.group)
    (hp : IsWeylTwistIso (A := A) (B := B) e W V p)
    (hg : ∀ (w : Z ⟶ W.group.X) (x : Z ⟶ M.space.bundle),
      W.action.act w x ≫ g.hom = V.action.act (w ≫ p.hom.hom.hom) (x ≫ g.hom))
    (t : M.Pointing Z) (q : A.datum.weylGroup ⋊[weylAction a] D) :
    mapPointing M N g (W.translate t q) = V.translate (mapPointing M N g t) ⟨e q.left, q.right⟩ := by
  apply ToralTwist.Pointing.ext
  · rfl
  · simp only [mapPointing, ToralTwist.Weyl.translate, hg]
    rw [hp t.frame q.left⁻¹, map_inv]

end Pointings

/-- Over a regular geometric point, character coordinates covariant under changes of
frame and lift give the same measure comparison for every pair of matching choices. -/
def HaarPointingStatement {A : BasedDatum.{i,u,y}} {B : BasedDatum.{j,u,z}} (ψ : Isogeny A B)
    {k : Type u} [Field k] {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)}
    {D : Type v} [Group D] {ρ : EtaleRightTorsor S D} {a : D →* A.datum.Aut} {b : D →* B.datum.Aut}
    {M : ToralTwist f ρ a} {N : ToralTwist f ρ b} (W : M.Weyl) (V : N.Weyl)
    (g : M.space.bundle ≅ N.space.bundle) (h : M.base.bundle ≅ N.base.bundle)
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (r : Spec (CommRingCat.of F) ⟶ S) (c : Over.mk r ⟶ M.base.bundle)
    (t t' : M.Pointing (geometricTest r (SeparableClosure F)))
    {T U : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine T.X.left] [IsAffine U.X.left]
    (l l' : A.X ≃ₗ[ℤ] geometricCharacters T) (m m' : B.X ≃ₗ[ℤ] geometricCharacters U) : Prop :=
  GoodCharacteristic k A.base → IsUnit (secondIndex ψ : k) → (∀ d, ψ.ActsTogether (a d) (b d)) →
  IsPairedTwistIso ψ M N g h → c.left ⁻¹ᵁ M.regular = ⊤ →
  t.lift ≫ M.cover = geometricProjection r (SeparableClosure F) ≫ c →
  t'.lift ≫ M.cover = geometricProjection r (SeparableClosure F) ≫ c →
  (∀ q, W.translate t q = t' → l' = (weylLift a q).weightEquiv.trans l) →
  (∀ q, V.translate (mapPointing M N g t) q = mapPointing M N g t' →
    m' = (weylLift b q).weightEquiv.trans m) →
  CompatibleSquare ψ ψ (l.trans l'.symm).toLinearMap (m.trans m'.symm).toLinearMap ∧
  ∀ (mu : pointMeasure T) (nu : pointMeasure U), PairedHaar ψ l m mu nu ↔ PairedHaar ψ l' m' mu nu

end Langlands.Ngo.Nonstandard
