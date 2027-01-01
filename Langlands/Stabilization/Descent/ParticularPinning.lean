import Langlands.Stabilization.Descent.ParticularHost
import Langlands.GroupScheme.AffineWeilEmbeddingProduct
import Langlands.GroupScheme.Reductive.StarAction
import Langlands.GroupScheme.Reductive.PinningBaseChange
import Langlands.GroupScheme.Lie.WeightSupportGalois
import Langlands.Endoscopy.TransferFactor.SplittingInvariant

/-! # The geometric pinning of a particular host -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct Classical

namespace Langlands.Stabilization.Descent.DescentGeometry

open GroupScheme GeometricCoefficients

namespace Host

variable {F : Type} [Field F] [NumberField F] {X : Triplet F} (h : Host X)

local notation "Kbar" => AlgebraicClosure F
local notation "B" => GroupScheme.baseChange (algebraBaseMap F Kbar)

local instance groupAffine : IsAffineHom X.group.G.X.hom := X.group.reductive.isAffineHom

local instance groupFiniteType : LocallyOfFiniteType X.group.G.X.hom := by
  have := X.group.reductive.smooth
  infer_instance

local instance geometricAffine : IsAffineHom ((B).obj X.group.G).X.hom := by
  change IsAffineHom (Limits.pullback.snd X.group.G.X.hom (algebraBaseMap F Kbar))
  infer_instance

/-- The automorphism at the rational marked point. -/
abbrev corrected := X.twist ≪≫ X.group.G.innerIso h.a

/-- Projection from the geometric group through the supplied isomorphism and the
embedding-product isomorphism to the factor for `τ`. -/
def projection (τ : h.E →ₐ[F] Kbar) : (B).obj X.group.G ⟶
    (GroupScheme.baseChange (Spec.map (CommRingCat.ofHom τ.toRingHom))).obj h.H :=
  (B).map h.e.hom ≫
    (AffineWeil.embeddingProductIso F h.E Kbar (fun _ => IsAlgClosed.splits _) h.H).hom ≫
      Limits.Pi.π (fun emb : h.E →ₐ[F] Kbar =>
        (GroupScheme.baseChange (Spec.map (CommRingCat.ofHom emb.toRingHom))).obj h.H) τ

/-- A pinning of the particular group indexed by all the geometric factors.
The Galois action is the ordinary action on the rational torus. -/
structure Pinning where
  d : GaloisPinningData F Kbar X.group.G
  pinned : d.toSplitPinning.Iso d.toSplitPinning
  group_eq : pinned.groupIso = (B).mapIso h.corrected
  rational : Endoscopy.TransferFactor.IsRationalSplitting d
  vectors : ∀ (σ : Kbar ≃ₐ[F] Kbar) (a b : d.base.support),
    (d.galoisAction σ).indexEquiv a.val = b.val →
    Lie.baseChangeGaloisEquiv F Kbar X.group.G σ (d.pinning.rootVector a) = d.pinning.rootVector b
  index : d.rootIndex ≃ (h.E →ₐ[F] Kbar) × h.pin.rootIndex
  simple : ∀ a, a ∈ d.base.support ↔ (index a).2 ∈ h.pin.base.support
  pairing : ∀ a b, d.rootDatum.pairing a b =
    if (index a).1 = (index b).1 then h.pin.rootDatum.pairing (index a).2 (index b).2 else 0
  twist : ∀ a, index (pinned.indexEquiv a) = ((index a).1, h.θ.indexEquiv (index a).2)
  galois : ∀ (σ : Kbar ≃ₐ[F] Kbar) a, index ((d.galoisAction σ).indexEquiv a) =
    (σ.toAlgHom.comp (index a).1, (index a).2)

/-- The pinning is compared with the actual scalar extensions of `h.pin` through
all the projections of `h.e`. -/
def Pinning.Compatible {h : Host X} (p : h.Pinning) : Prop :=
  ∀ τ : h.E →ₐ[F] Kbar,
    letI : Algebra h.E Kbar := τ.toRingHom.toAlgebra
    let c := algebraBaseMap h.E Kbar
    ∃ t : p.d.toSplitPinning.torus ⟶ (CommGroupScheme.baseChange c).obj h.pin.torus,
      p.d.toSplitPinning.inclusion ≫ h.projection τ =
        CommGroupScheme.groupHom t ≫ (GroupScheme.baseChange c).map h.pin.inclusion ∧
      (∀ a, (p.index a).1 = τ → p.d.rootDatum.root a =
        t ≫ characterLattice.baseChange c h.pin.torus (h.pin.rootDatum.root (p.index a).2)) ∧
      (∀ a, p.d.rootDatum.coroot a ≫ t = if (p.index a).1 = τ then
        cocharacterLattice.baseChange c h.pin.torus (h.pin.rootDatum.coroot (p.index a).2)
        else 0) ∧
      (∀ a : p.d.base.support,
        Lie.targetMapLinear (h.projection τ) (CommRingCat.of Kbar) (p.d.pinning.rootVector a) =
          if (p.index a).1 = τ then Lie.schemeScalarExtension (K := Kbar) h.H
            (1 ⊗ₜ[h.E] h.pin.pinning.rootVector ⟨(p.index a).2, (p.simple a).mp a.2⟩) else 0)

end Host

/-- Existence of the pinned geometric factor comparison for any particular witness. -/
def ParticularPinningStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {X : Triplet F} (h : Host X),
    ∃ p : h.Pinning, p.Compatible

end Langlands.Stabilization.Descent.DescentGeometry
