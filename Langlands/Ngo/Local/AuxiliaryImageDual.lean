import Langlands.Endoscopy.ConnectedCentreWeyl
import Langlands.Ngo.Local.InertiaImageTransport
import Langlands.Ngo.Local.WeylTransport

/-! # The dual of the auxiliary image on cocharacter coinvariants -/

noncomputable section

namespace Langlands.Ngo.Local

open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard
open Langlands.Endoscopy.ConnectedCentreDatum
open CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme.Diagonalizable

universe u v t z r s l m

variable (D : BasedDatum.{u,v,v}) {I : Type t} [Group I] (w w' : I →* D.datum.weylGroup)

/-- The character group of the auxiliary image dual. -/
abbrev auxiliaryImage := inertiaImage (intertwiner D w)

/-- The quotient defining the closed immersion into the original dual torus. -/
abbrev auxiliaryProjection : D.Y →+ auxiliaryImage D w :=
  inertiaImageProjection (intertwiner D w)

/-- Under transport by `a`, the comparison on character groups is contravariant.
Its dual carries the original closed subgroup to the transported one. -/
def IdentifiesAuxiliaryImages (a : D.datum.Aut) : Prop :=
  ∃! e : auxiliaryImage D w' ≃+ auxiliaryImage D w,
    e.toAddMonoidHom.comp (auxiliaryProjection D w') =
      (auxiliaryProjection D w).comp a.coweightMap.toAddMonoidHom ∧
    ∀ R : CommRingCat.{v},
      restrictMap R e.toAddMonoidHom ≫ restrictMap R (auxiliaryProjection D w') =
        restrictMap R (auxiliaryProjection D w) ≫ restrictMap R a.coweightMap.toAddMonoidHom

/-- The concrete connected-centre construction gives the Weyl criterion, a
natural closed immersion, transport under a change of cameral point, and the
quotient action when the ambient datum action restricts to Weyl inertia. -/
def AuxiliaryImageDualStatement : Prop :=
  ∀ D : BasedDatum.{u,v,v},
    (∀ {I : Type t} [Group I] (w : I →* D.datum.weylGroup),
      (∀ R : CommRingCat.{v}, IsClosedImmersion (restrictMap R (auxiliaryProjection D w)).hom.hom.left) ∧
      (∀ {K : Type z} [Field K] [IsAlgClosed K] (κ : Multiplicative D.Y →* Kˣ),
        (∃! χ : Multiplicative (auxiliaryImage D w) →* Kˣ,
          χ.comp (auxiliaryProjection D w).toMultiplicative = κ) ↔
            w.range ≤ dualRootWeyl D κ) ∧
      (∀ (w' : I →* D.datum.weylGroup) (a : D.datum.Aut) (δ : I ≃* I),
        (∀ i, (w' (δ i)).val = a * (w i).val * a⁻¹) → IdentifiesAuxiliaryImages D w w' a)) ∧
    (∀ (F : Type r) [Field F] {Ω : Type s} [Field Ω] [Algebra F Ω]
      {k : Type l} [Field k] [Algebra k Ω] {A : Type m} [CommRing A] [Algebra k A]
      (ρ : D.datum.weylGroup →* (A →ₐ[k] A)) (x : A →ₐ[k] Ω) (h : HasFreeOrbit F ρ x)
      (u : D.datum.weylGroup),
      ∃ h' : HasFreeOrbit F ρ (x.comp (ρ u)),
        IdentifiesAuxiliaryImages D (monodromy F ρ x h)
          (monodromy F ρ (x.comp (ρ u)) h') (u⁻¹).val) ∧
    (∀ {G : Type t} [Group G] (S : Subgroup G) [S.Normal] (w : S →* D.datum.weylGroup)
      (a : G →* D.datum.Aut) (_ : ∀ i : S, a i.val = (w i).val),
      let q := auxiliaryProjection D w
      ∃! ξ : Representation ℤ (G ⧸ S) (auxiliaryImage D w),
        ∀ g : G, (∀ y, ξ (QuotientGroup.mk g) (q y) = q (((a g)⁻¹).coweightMap y)) ∧
          ∀ R : CommRingCat.{v},
            restrictMap R (ξ (QuotientGroup.mk g)).toAddMonoidHom ≫ restrictMap R q =
              restrictMap R q ≫ restrictMap R ((a g)⁻¹).coweightMap.toAddMonoidHom)

end Langlands.Ngo.Local
