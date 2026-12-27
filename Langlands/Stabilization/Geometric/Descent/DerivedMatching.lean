import Langlands.Stabilization.Geometric.Descent.DerivedSupport
import Langlands.Stabilization.Geometric.UnipotentLocalizationProof

/-! # Matching derived distributions by restriction near the unipotent set -/

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent

open TrivialQuotient UnipotentLocalization

variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F} {S : Finset (Place F)}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {T : GeometricTests ζ S}
    {A : DistributionBasis ζ S T}
    {U : GeometricTests (globalCharacter G) S} {D : DistributionBasis (globalCharacter G) S U}
    {B : DerivedBasis D} {C : DerivedBasis A}

/-- Agreement on the derived group near its unipotent locus, expressed
using the support of the difference of the two restricted tests. -/
def DerivedBasis.sameGerm (C : DerivedBasis A) (L : C.source.Restriction U)
    (f : U.space) (g : T.space) : Prop :=
  Disjoint (C.source.U.support (L.restrict f - C.restriction.restrict g))
    (unipotentTranslates (globalTorus C.source.H) S)

theorem DerivedBasis.eval_sameGerm {L : C.source.Restriction U} {f : U.space} {g : T.space}
    (h : C.sameGerm L f g) (d : C.source.D.Dunip) :
    L.induce d f = C.restriction.induce d g := by
  have hs : UnipotentSupported C.source.U d.val := by
    obtain ⟨x, hx⟩ := d
    change UnipotentSupported _ x
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, ha, rfl⟩ := hy
      exact invariant_unipotentSupported ha
    | zero => exact fun _ _ => rfl
    | add _ _ _ _ hx hy =>
      intro t ht
      rw [LinearMap.add_apply, hx t ht, hy t ht, add_zero]
    | smul _ _ _ hx =>
      intro t ht
      rw [LinearMap.smul_apply, hx t ht, smul_zero]
  exact sub_eq_zero.mp ((map_sub d.val _ _).symm.trans (hs _ h))

/-- The two restriction maps use the same derived source. Each test admits
a counterpart on the other side with the same derived germ. -/
structure DerivedMatching (B : DerivedBasis D) (C : DerivedBasis A) where
  plain : C.source.Restriction U
  image : plain.image C.action = B.image
  lift : ∀ g, ∃ f, C.sameGerm plain f g
  descend : ∀ f, ∃ g, C.sameGerm plain f g

namespace DerivedMatching

variable (P : DerivedMatching B C)

/-- Representatives in the common fixed subspace. -/
private theorem present (d : B.image) :
    ∃ u ∈ C.action.fixed, P.plain.induce u = d.val := by
  exact (show B.image ≤ P.plain.image C.action from P.image.ge) d.property

private def forward (d : B.image) : C.image :=
  ⟨_, (P.present d).choose, (P.present d).choose_spec.1, rfl⟩

private theorem forward_eval (d : B.image) {f : U.space} {g : T.space}
    (h : C.sameGerm P.plain f g) : (P.forward d).val g = d.val f := by
  exact (DerivedBasis.eval_sameGerm h (P.present d).choose).symm.trans
    (congrArg (fun u => u f) (P.present d).choose_spec.2)

private def backward (d : C.image) : B.image := by
  have h : ∃ u ∈ C.action.fixed, C.restriction.induce u = d.val := d.property
  exact ⟨P.plain.induce h.choose, by rw [← P.image]; exact ⟨_, h.choose_spec.1, rfl⟩⟩

private theorem backward_eval (d : C.image) {f : U.space} {g : T.space}
    (h : C.sameGerm P.plain f g) : (P.backward d).val f = d.val g := by
  have h' : ∃ u ∈ C.action.fixed, C.restriction.induce u = d.val := d.property
  exact (DerivedBasis.eval_sameGerm h h'.choose).trans (congrArg (fun u => u g) h'.choose_spec.2)

/-- Canonical change of central data on the image of derived distributions. -/
def equiv : B.image ≃ₗ[ℂ] C.image where
  toFun := P.forward
  invFun := P.backward
  left_inv d := by
    apply Subtype.ext
    apply LinearMap.ext
    intro f
    obtain ⟨g, h⟩ := P.descend f
    exact (P.backward_eval _ h).trans (P.forward_eval d h)
  right_inv d := by
    apply Subtype.ext
    apply LinearMap.ext
    intro g
    obtain ⟨f, h⟩ := P.lift g
    exact (P.forward_eval _ h).trans (P.backward_eval d h)
  map_add' d d' := by
    apply Subtype.ext
    apply LinearMap.ext
    intro g
    obtain ⟨f, h⟩ := P.lift g
    exact (P.forward_eval _ h).trans (congrArg₂ (· + ·)
      (P.forward_eval d h).symm (P.forward_eval d' h).symm)
  map_smul' c d := by
    apply Subtype.ext
    apply LinearMap.ext
    intro g
    obtain ⟨f, h⟩ := P.lift g
    exact (P.forward_eval _ h).trans (congrArg (c • ·) (P.forward_eval d h).symm)

theorem equiv_apply (d : B.image) {f : U.space} {g : T.space}
    (h : C.sameGerm P.plain f g) : (P.equiv d).val g = d.val f := P.forward_eval d h

theorem equiv_unique (E : B.image ≃ₗ[ℂ] C.image)
    (h : ∀ d : B.image, ∀ f g, C.sameGerm P.plain f g → (E d).val g = d.val f) : E = P.equiv := by
  apply LinearEquiv.ext
  intro d
  apply Subtype.ext
  apply LinearMap.ext
  intro g
  obtain ⟨f, hf⟩ := P.lift g
  exact (h d f g hf).trans (P.equiv_apply d hf).symm

end DerivedMatching

/-- Stable derived basis vectors as elements of the derived image. -/
def DerivedBasis.vector (C : DerivedBasis A) : ↥C.labels ↪ C.image where
  toFun a := ⟨A.stableUnip a.val, a.property⟩
  inj' _ _ h := Subtype.ext (A.stableUnip.injective (congrArg Subtype.val h))

namespace DerivedMatching

variable (P : DerivedMatching B C)

/-- The compatibility of the two choices of stable derived basis in §1. -/
def Aligned : Prop := Set.range (P.equiv ∘ B.vector) = Set.range C.vector

private def changeRange (h : P.Aligned) :
    ↥(Set.range (P.equiv ∘ B.vector)) ≃ ↥(Set.range C.vector) :=
  Equiv.subtypeEquivRight fun x => Set.ext_iff.mp h x

/-- Recover the correspondence on indices from equality of the sets of
basis distributions. -/
def labels (h : P.Aligned) : ↥B.labels ≃ ↥C.labels :=
  ((Equiv.ofInjective (P.equiv ∘ B.vector) (P.equiv.injective.comp B.vector.injective)).trans
    (P.changeRange h)).trans (Equiv.ofInjective C.vector C.vector.injective).symm

theorem vector_labels (h : P.Aligned) (a : ↥B.labels) :
    C.vector (P.labels h a) = P.equiv (B.vector a) := by
  exact congrArg Subtype.val ((Equiv.ofInjective C.vector C.vector.injective).apply_symm_apply
    ((P.changeRange h) ((Equiv.ofInjective (P.equiv ∘ B.vector)
      (P.equiv.injective.comp B.vector.injective)) a)))

theorem labels_iff (h : P.Aligned) (a : ↥B.labels) (b : ↥C.labels) :
    P.labels h a = b ↔ ∀ f g, C.sameGerm P.plain f g →
      D.stableUnip a.val f = A.stableUnip b.val g := by
  constructor
  · rintro rfl f g hfg
    change (B.vector a).val f = (C.vector (P.labels h a)).val g
    rw [P.vector_labels h]
    exact (P.equiv_apply _ hfg).symm
  · intro he
    apply C.vector.injective
    rw [P.vector_labels h]
    apply Subtype.ext
    apply LinearMap.ext
    intro g
    obtain ⟨f, hf⟩ := P.lift g
    exact (P.equiv_apply _ hf).trans (he f g hf)

end DerivedMatching
end Langlands.Stabilization.Geometric.Descent
