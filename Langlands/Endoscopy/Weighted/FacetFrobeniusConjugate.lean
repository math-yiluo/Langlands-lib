import Langlands.Endoscopy.Weighted.FacetFrobeniusDescent
import Langlands.GroupScheme.Descent.GaloisConjugateDifferential
import Langlands.GroupScheme.Torus.FiniteGaloisCharacterDescent
import Langlands.GroupScheme.Reductive.PinnedWeylInner
import Langlands.GroupScheme.Absolute.QuotientNormalizer
import Langlands.GroupScheme.Descent.PullHomCoherence
import Langlands.GroupScheme.Torus.LatticeGalois
import Langlands.Endoscopy.Weighted.DiagramPinnedAlignmentProof
import Batteries.Tactic.OpenPrivate

/-! # Galois conjugates of pinned automorphisms of a split group -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section Inner

variable {K : Type u} [Field K] {D : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom D.X.hom] (p : SplitPinning D)

open private Langlands.Endoscopy.Weighted.DiagramPinnedAlignment.inner_of_fixes_torus from
  Langlands.Endoscopy.Weighted.DiagramPinnedAlignmentProof

/-- Over an algebraically closed field an automorphism fixing the torus of a
split pinning is inner, given by a point of the torus. -/
theorem SplitPinning.exists_innerIso_of_fixes_torus [IsAlgClosed K] (f : D ≅ D)
    (hf : p.inclusion ≫ f.hom = p.inclusion) : ∃ z : rationalPoints D, f = D.innerIso z :=
  Langlands.Endoscopy.Weighted.DiagramPinnedAlignment.inner_of_fixes_torus p f hf

end Inner

section Galois

/-- Pulling back along the identity does nothing. -/
theorem pullHom_id_base {B S : Scheme.{u}} (b : S ⟶ B) (h : 𝟙 S ≫ b = b) {G H : GroupScheme B}
    (a : (GroupScheme.baseChange b).obj G ⟶ (GroupScheme.baseChange b).obj H) :
    Descent.pullHom (𝟙 S) h h a = a := by
  apply Grp.hom_ext
  apply Over.OverMorphism.ext
  apply Limits.pullback.hom_ext
  · have e := Descent.pullHom_eval (𝟙 S) h h a (Limits.pullback.fst G.X.hom b)
      (Limits.pullback.snd G.X.hom b) Limits.pullback.condition
    have hl : Limits.pullback.lift (Limits.pullback.fst G.X.hom b)
        (Limits.pullback.snd G.X.hom b ≫ 𝟙 S)
        (by rw [Category.comp_id, Limits.pullback.condition]) = 𝟙 _ := by
      apply Limits.pullback.hom_ext <;> simp
    rw [Limits.pullback.lift_fst_snd, Category.id_comp, hl, Category.id_comp] at e
    exact e
  · exact (Over.w (Descent.pullHom (𝟙 S) h h a).hom.hom).trans (Over.w a.hom.hom).symm

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
  {G : GroupScheme (Spec (CommRingCat.of k))}

theorem descentConjugate_one
    (f : (GroupScheme.baseChange (algebraBaseMap k E)).obj G ⟶
      (GroupScheme.baseChange (algebraBaseMap k E)).obj G) :
    descentConjugate (algebraBaseMap k E) (galoisBaseMap k E 1) (galoisBaseMap_over k E 1) f = f := by
  have key : ∀ (q : Spec (CommRingCat.of E) ⟶ Spec (CommRingCat.of E)) (hq : q = 𝟙 _)
      (h : q ≫ algebraBaseMap k E = algebraBaseMap k E), Descent.pullHom q h h f = f := by
    rintro q rfl h
    exact pullHom_id_base _ h f
  exact key _ (galoisBaseMap_one k E) (galoisBaseMap_over k E 1)

theorem descentConjugate_mul (σ τ : E ≃ₐ[k] E)
    (f : (GroupScheme.baseChange (algebraBaseMap k E)).obj G ⟶
      (GroupScheme.baseChange (algebraBaseMap k E)).obj G) :
    descentConjugate (algebraBaseMap k E) (galoisBaseMap k E (σ * τ))
        (galoisBaseMap_over k E (σ * τ)) f =
      descentConjugate (algebraBaseMap k E) (galoisBaseMap k E σ) (galoisBaseMap_over k E σ)
        (descentConjugate (algebraBaseMap k E) (galoisBaseMap k E τ)
          (galoisBaseMap_over k E τ) f) := by
  have key : ∀ (q : Spec (CommRingCat.of E) ⟶ Spec (CommRingCat.of E))
      (hq : q = galoisBaseMap k E σ ≫ galoisBaseMap k E τ)
      (h : q ≫ algebraBaseMap k E = algebraBaseMap k E),
      Descent.pullHom q h h f =
        Descent.pullHom (galoisBaseMap k E σ ≫ galoisBaseMap k E τ)
          ((Category.assoc _ _ _).trans ((congrArg (fun b => galoisBaseMap k E σ ≫ b)
            (galoisBaseMap_over k E τ)).trans (galoisBaseMap_over k E σ)))
          ((Category.assoc _ _ _).trans ((congrArg (fun b => galoisBaseMap k E σ ≫ b)
            (galoisBaseMap_over k E τ)).trans (galoisBaseMap_over k E σ))) f := by
    rintro q rfl h
    rfl
  exact (key _ (galoisBaseMap_mul k E σ τ) (galoisBaseMap_over k E (σ * τ))).trans
    (Descent.pullHom_pullHom (galoisBaseMap k E τ) (galoisBaseMap k E σ)
      (galoisBaseMap_over k E τ) (galoisBaseMap_over k E τ) (galoisBaseMap_over k E σ)
      (galoisBaseMap_over k E σ) f).symm

/-- The Galois conjugate of an automorphism as an automorphism. -/
def descentConjugateIso (σ : E ≃ₐ[k] E)
    (f : (GroupScheme.baseChange (algebraBaseMap k E)).obj G ≅
      (GroupScheme.baseChange (algebraBaseMap k E)).obj G) :
    (GroupScheme.baseChange (algebraBaseMap k E)).obj G ≅
      (GroupScheme.baseChange (algebraBaseMap k E)).obj G where
  hom := descentConjugate (algebraBaseMap k E) (galoisBaseMap k E σ) (galoisBaseMap_over k E σ)
    f.hom
  inv := descentConjugate (algebraBaseMap k E) (galoisBaseMap k E σ) (galoisBaseMap_over k E σ)
    f.inv
  hom_inv_id := by rw [← descentConjugate_comp, f.hom_inv_id, descentConjugate_id]
  inv_hom_id := by rw [← descentConjugate_comp, f.inv_hom_id, descentConjugate_id]

/-- The Galois group acts on the automorphisms of a base-changed group by conjugation. -/
def galoisAutAction :
    (E ≃ₐ[k] E) →* MulAut (CategoryTheory.Aut ((GroupScheme.baseChange (algebraBaseMap k E)).obj G)) :=
  MonoidHom.mk' (fun σ =>
    { toFun := fun f => CategoryTheory.Aut.of (descentConjugateIso σ f.asIso)
      invFun := fun f => CategoryTheory.Aut.of (descentConjugateIso σ⁻¹ f.asIso)
      left_inv := fun f => by
        apply CategoryTheory.Aut.ext
        apply Iso.ext
        change descentConjugate _ _ _ (descentConjugate _ _ _ f.asIso.hom) = f.asIso.hom
        rw [← descentConjugate_mul, inv_mul_cancel, descentConjugate_one]
      right_inv := fun f => by
        apply CategoryTheory.Aut.ext
        apply Iso.ext
        change descentConjugate _ _ _ (descentConjugate _ _ _ f.asIso.hom) = f.asIso.hom
        rw [← descentConjugate_mul, mul_inv_cancel, descentConjugate_one]
      map_mul' := fun f g => by
        apply CategoryTheory.Aut.ext
        apply Iso.ext
        exact descentConjugate_comp _ _ _ g.asIso.hom f.asIso.hom })
    (fun σ τ => MulEquiv.ext fun f =>
      CategoryTheory.Aut.ext (Iso.ext (descentConjugate_mul σ τ f.asIso.hom)))

theorem galoisAutAction_hom (σ : E ≃ₐ[k] E)
    (f : CategoryTheory.Aut ((GroupScheme.baseChange (algebraBaseMap k E)).obj G)) :
    (galoisAutAction σ f).asIso.hom =
      descentConjugate (algebraBaseMap k E) (galoisBaseMap k E σ) (galoisBaseMap_over k E σ)
        f.asIso.hom := rfl

end Galois

section Conjugate

variable {k E : Type u} [Field k] [Field E] [Algebra k E] [IsAlgClosed E]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]

local instance conjugateBaseChangeAffine :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap k E)).obj G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap k E))
  infer_instance

/-- If the Galois action of `σ` on the root datum of a pinning with torus defined
over `k` is trivial, the Galois conjugate by `σ` of a pinned automorphism differs
from it by an inner automorphism. -/
theorem GaloisPinningData.exists_descentConjugate_basedRootDatumAutLift
    (d : GaloisPinningData k E G) (σ : E ≃ₐ[k] E) (hσ : d.galoisAction σ = 1)
    (e : d.toSplitPinning.basedRootDatumAut) :
    ∃ z : rationalPoints ((GroupScheme.baseChange (algebraBaseMap k E)).obj G),
      descentConjugate (algebraBaseMap k E) (galoisBaseMap k E σ) (galoisBaseMap_over k E σ)
        (d.toSplitPinning.basedRootDatumAutLift e).asIso.hom =
      (((GroupScheme.baseChange (algebraBaseMap k E)).obj G).innerIso z).hom ≫
        (d.toSplitPinning.basedRootDatumAutLift e).asIso.hom := by
  set φ := (d.toSplitPinning.basedRootDatumAutLift e).asIso with hφ
  set τ := (d.toSplitPinning.basedRootDatumAutTorusLift e).asIso with hτ
  have hsq := d.toSplitPinning.basedRootDatumAutLift_square e
  have hχ : ∀ χ, characterLattice.galoisRepresentation k E d.torus σ χ = χ := by
    intro χ
    have h := congrArg (fun g : d.toSplitPinning.rootDatum.Aut => g.weightEquiv χ) hσ
    exact h
  have hT : galoisHomTransport σ τ.hom = τ.hom := by
    apply d.isSplitTorus.hom_ext_of_characters
    intro χ
    have h := galoisHomTransport_comp σ τ.hom χ
    rw [hχ, hχ] at h
    exact h
  have hdC : CommGroupScheme.groupHom (galoisHomTransport σ τ.hom) =
      descentConjugate (algebraBaseMap k E) (galoisBaseMap k E σ) (galoisBaseMap_over k E σ)
        (CommGroupScheme.groupHom τ.hom) := rfl
  have hincl : d.toSplitPinning.inclusion =
      (GroupScheme.baseChange (algebraBaseMap k E)).map d.inclusion := rfl
  have key : d.toSplitPinning.inclusion ≫
      descentConjugate (algebraBaseMap k E) (galoisBaseMap k E σ) (galoisBaseMap_over k E σ)
        φ.hom = d.toSplitPinning.inclusion ≫ φ.hom := by
    rw [hincl]
    rw [← descentConjugate_baseChange (algebraBaseMap k E) (galoisBaseMap k E σ)
      (galoisBaseMap_over k E σ) d.inclusion, ← descentConjugate_comp]
    rw [← hincl, hsq, descentConjugate_comp, hincl, descentConjugate_baseChange, ← hdC, hT,
      ← hincl, hsq]
    rfl
  let f := descentConjugateIso σ φ ≪≫ φ.symm
  have hf : d.toSplitPinning.inclusion ≫ f.hom = d.toSplitPinning.inclusion := by
    change d.toSplitPinning.inclusion ≫
      (descentConjugate (algebraBaseMap k E) (galoisBaseMap k E σ) (galoisBaseMap_over k E σ)
        φ.hom ≫ φ.inv) = _
    rw [← Category.assoc, key, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  obtain ⟨z, hz⟩ := d.toSplitPinning.exists_innerIso_of_fixes_torus f hf
  refine ⟨z, ?_⟩
  have h := congrArg Iso.hom hz
  change descentConjugate (algebraBaseMap k E) (galoisBaseMap k E σ) (galoisBaseMap_over k E σ)
    φ.hom ≫ φ.inv = _ at h
  rw [← h, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end Conjugate

end Langlands.GroupScheme
