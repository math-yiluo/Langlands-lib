import Langlands.Endoscopy.Weighted.CurveFrameExtension
import Langlands.Endoscopy.Weighted.BranchSplitting
import Langlands.Ngo.Hitchin.KernelGluingPoints
import Langlands.Ngo.Hitchin.KernelGluingCoordinate
import Mathlib.AlgebraicGeometry.Morphisms.Integral

/-! # Closed points of the geometric curve via residue embeddings -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open Langlands.Ngo Langlands.Ngo.Hitchin Langlands.Ngo.FamilyDisc
open Langlands.Ngo.Hitchin.DiscProduct Langlands.Ngo.Hitchin.KernelGluing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

namespace Langlands.Endoscopy.Weighted.CurveFrame
variable {k : Type u} [Field k] (X : Over (Spec (.of k)))
local notation "Ω" => AlgebraicClosure k
local notation "t₀" => fieldMap (k := k) Ω

/-- The geometric curve as a scheme over the algebraic closure. -/
abbrev geometricCurve : Over (Spec (.of Ω)) := Over.mk (projection X (Over.mk t₀))

/-- Residue embeddings over the ground field with the scalar structure from the curve. -/
abbrev Embeddings (x : Places X) :=
  letI := scalars X x.val
  X.left.residueField x.val →ₐ[k] Ω

/-- A residue embedding gives a geometric point of the original curve. -/
def residuePoint (x : Places X) (φ : Embeddings X x) : Over.mk t₀ ⟶ X := by
  let _ := scalars X x.val
  exact Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ X.left.fromSpecResidueField x.val) (by
    rw [Category.assoc, residueMap_eq]
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext φ.commutes)))

theorem residuePoint_apply (x : Places X) (φ : Embeddings X x) (z : Spec (.of Ω)) :
    (residuePoint X x φ).left z = x.val := by
  let _ := scalars X x.val
  exact X.left.fromSpecResidueField_apply x.val ((Spec.map (CommRingCat.ofHom φ.toRingHom)) z)

private theorem residuePoint_injective : Function.Injective
    (fun b : Σ x : Places X, Embeddings X x => residuePoint X b.1 b.2) := by
  rintro ⟨x,φ⟩ ⟨y,ψ⟩ h
  change residuePoint X x φ = residuePoint X y ψ at h
  have hxy : x = y := by
    apply Subtype.ext
    rw [← residuePoint_apply X x φ (IsLocalRing.closedPoint Ω), h, residuePoint_apply]
  subst y
  let _ := scalars X x.val
  have : IsClosedImmersion (X.left.fromSpecResidueField x.val) :=
    isClosed_singleton_iff_isClosedImmersion.mp x.property
  have he : Spec.map (CommRingCat.ofHom φ.toRingHom) = Spec.map (CommRingCat.ofHom ψ.toRingHom) :=
    (cancel_mono (X.left.fromSpecResidueField x.val)).mp (congrArg (fun p => p.left) h)
  have hh : φ = ψ := AlgHom.ext fun a =>
    congrArg (fun m => CommRingCat.Hom.hom m a) (Spec.map_injective he)
  rw [hh]

variable [IsSeparated X.hom]

private theorem residuePoint_surjective : Function.Surjective
    (fun b : Σ x : Places X, Embeddings X x => residuePoint X b.1 b.2) := by
  intro p
  obtain ⟨⟨x,φ⟩,hp⟩ := (Scheme.SpecToEquivOfField Ω X.left).symm.surjective p.left
  rw [Scheme.SpecToEquivOfField_symm_apply] at hp
  have hx : IsClosed ({x} : Set X.left) := by
    have : IsIntegralHom (p.left ≫ X.hom) := by
      rw [Over.w]
      change IsIntegralHom (Spec.map (CommRingCat.ofHom (algebraMap k Ω)))
      exact IsIntegralHom.SpecMap_iff.mpr (algebraMap_isIntegral_iff.mpr inferInstance)
    have := IsIntegralHom.of_comp p.left X.hom
    have he : p.left (IsLocalRing.closedPoint Ω) = x := by
      rw [← hp]
      exact X.left.fromSpecResidueField_apply x ((Spec.map φ) (IsLocalRing.closedPoint Ω))
    rw [← he, ← Set.image_singleton]
    exact p.left.isClosedMap _ (IsLocalRing.isClosed_singleton_closedPoint _)
  let _ := scalars X x
  have he : Spec.map φ ≫ X.left.fromSpecResidueField x ≫ X.hom = t₀ := by
    rw [← Category.assoc, hp, Over.w]
    rfl
  rw [residueMap_eq] at he
  change Spec.map φ ≫ Spec.map (CommRingCat.ofHom (algebraMap k (X.left.residueField x))) =
    Spec.map (CommRingCat.ofHom (algebraMap k Ω)) at he
  rw [← Spec.map_comp] at he
  let ψ : Embeddings X ⟨x,hx⟩ := { φ.hom with
    commutes' := fun a => congrArg (fun m => CommRingCat.Hom.hom m a) (Spec.map_injective he) }
  exact ⟨⟨⟨x,hx⟩,ψ⟩, Over.OverMorphism.ext hp⟩

/-- Decompose the geometric points according to their closed image and residue embedding. -/
def residuePointsEquiv : (Σ x : Places X, Embeddings X x) ≃ (Over.mk t₀ ⟶ X) :=
  Equiv.ofBijective _ ⟨residuePoint_injective X, residuePoint_surjective X⟩

variable [LocallyOfFiniteType X.hom]

omit [IsSeparated X.hom] in
private theorem mark_bijective : Function.Bijective (fun p : Over.mk t₀ ⟶ X =>
    (⟨markPoint X t₀ p, isClosed_mark X t₀ p⟩ : BranchSplitting.Closed (geom X))) := by
  refine ⟨fun _ _ h => mark_injective X t₀ (congrArg Subtype.val h), ?_⟩
  rintro ⟨y,hy⟩
  let p := pointOfClosedPoint (projection X (Over.mk t₀)) y hy
  have hp : p ≫ projection X (Over.mk t₀) = 𝟙 _ := pointOfClosedPoint_comp _ _ _
  refine ⟨toPoint X t₀ p hp, Subtype.ext ?_⟩
  change mark X (toPoint X t₀ p hp) (IsLocalRing.closedPoint Ω) = y
  rw [mark_toPoint]
  exact pointOfClosedPoint_apply _ _ _ _

/-- Closed geometric points in residue embedding coordinates. -/
def geometricPlaces : (Σ x : Places X, Embeddings X x) ≃ BranchSplitting.Closed (geom X) :=
  (residuePointsEquiv X).trans (Equiv.ofBijective _ (mark_bijective X))

theorem geometricPlaces_val (x : Places X) (φ : Embeddings X x) :
    (geometricPlaces X ⟨x,φ⟩).val = markPoint X t₀ (residuePoint X x φ) := rfl

end Langlands.Endoscopy.Weighted.CurveFrame
