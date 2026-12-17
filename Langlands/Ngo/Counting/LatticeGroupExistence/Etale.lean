import Langlands.Ngo.Counting.LatticeGroupExistence.Descent
import Langlands.AlgebraicGeometry.AlgebraicSpace.FieldSchemePoints
import Langlands.AlgebraicGeometry.SurjectiveReducedEpi
import Langlands.GroupScheme.DominantHomFlat
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Langlands.AlgebraicGeometry.Morphisms.GenericFiniteness

/-! # Detecting étale isomorphisms and translation fibres over a field -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting.LatticeQuotient
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.AlgebraicGeometry.AlgebraicSpace.FieldSchemePoints
open Langlands.AlgebraicGeometry.SurjectiveReducedEpi

variable {k : Type u} [Field k]

abbrev Test (k : Type u) [Field k] := Over.mk (Spec.algebraMap k (AlgebraicClosure k))

variable {X Y : Over (Spec (.of k))}

lemma closed_lift (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom]
    (x : X.left) (hx : IsClosed ({x} : Set X.left)) :
    ∃ p : Test k ⟶ X, ∃ r : Spec (.of (AlgebraicClosure k)) ⟶ Spec (X.left.residueField x),
      Epi r ∧ p.left = r ≫ X.left.fromSpecResidueField x := by
  let := residueFieldAlgebra X.hom x
  have := residueField_finiteDimensional X.hom x hx
  let j : X.left.residueField x →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  let r := Spec.map (CommRingCat.ofHom j.toRingHom)
  refine ⟨Over.homMk (r ≫ X.left.fromSpecResidueField x) ?_, r, epi_SpecMap_of_fields _, rfl⟩
  rw [Category.assoc, ← Spec.map_preimage (X.left.fromSpecResidueField x ≫ X.hom)]
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  congr 1
  ext a
  exact j.commutes a

lemma etale_ext [Etale X.hom] (a b : X ⟶ Y)
    (h : ∀ p : Test k ⟶ X, p ≫ a = p ≫ b) : a = b := by
  have : IsReduced X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field k _ X.hom
  have := Langlands.AlgebraicGeometry.GenericFiniteness.locallyQuasiFinite_of_formallyUnramified X.hom
  have : IsLocallyArtinian X.left := IsLocallyArtinian.of_locallyQuasiFinite X.hom
  apply Over.OverMorphism.ext
  apply Langlands.AlgebraicGeometry.SurjectiveReducedEpi.ext_of_fromSpecResidueField_eq
  intro x
  obtain ⟨p, r, _, hp⟩ := closed_lift X x isClosed_singleton
  apply (cancel_epi r).mp
  rw [← Category.assoc, ← Category.assoc, ← hp]
  exact congrArg (fun f => f.left) (h p)

lemma surjective_on_scheme {U V : Scheme.{u}} (f : U ⟶ V) [Etale f]
    (s : V ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (h : ∀ y : Spec (.of (AlgebraicClosure k)) ⟶ V, y ≫ s = Spec.algebraMap k (AlgebraicClosure k) →
      ∃ x, x ≫ f = y) : Surjective f := by
  constructor
  intro z
  obtain ⟨w, hw, hzw⟩ := exists_closed_specialization s z
  have : LocallyOfFiniteType (Over.mk s).hom := ‹LocallyOfFiniteType s›
  obtain ⟨p, r, _, hp⟩ := closed_lift (Over.mk s) w hw
  obtain ⟨x, hx⟩ := h p.left (Over.w p)
  apply hzw.mem_open f.isOpenMap.isOpen_range
  refine ⟨x (IsLocalRing.closedPoint (AlgebraicClosure k)), ?_⟩
  rw [← Scheme.Hom.comp_apply, hx, hp, Scheme.Hom.comp_apply]
  exact (Over.mk s).left.fromSpecResidueField_apply w _

lemma surj [LocallyOfFiniteType Y.hom] (f : X ⟶ Y) [Etale f.left]
    (h : Function.Surjective (fun x : Test k ⟶ X => x ≫ f)) : Surjective f.left := by
  apply surjective_on_scheme f.left Y.hom
  intro y hy
  obtain ⟨x, hx⟩ := h (Over.homMk y hy)
  exact ⟨x.left, congrArg (fun a => a.left) hx⟩

/-- The diagonal of an étale morphism is open, so bijectivity on geometric
points implies an isomorphism even for nonreduced schemes. -/
lemma iso [LocallyOfFiniteType Y.hom] (f : X ⟶ Y) [Etale f.left]
    (h : Function.Bijective (fun x : Test k ⟶ X => x ≫ f)) : IsIso f := by
  let s := pullback.fst f.left f.left ≫ f.left ≫ Y.hom
  have : LocallyOfFiniteType s := by unfold s; infer_instance
  have : Surjective (pullback.diagonal f.left) := by
    apply surjective_on_scheme _ s
    intro y hy
    let a : Test k ⟶ X := Over.homMk (y ≫ pullback.fst f.left f.left) (by
      rw [Category.assoc, ← Over.w f]
      exact hy)
    let b : Test k ⟶ X := Over.homMk (y ≫ pullback.snd f.left f.left) (by
      rw [Category.assoc, ← Over.w f, ← pullback.condition_assoc]
      exact hy)
    have hab : a = b := h.1 (Over.OverMorphism.ext (by
      change (y ≫ pullback.fst _ _) ≫ f.left = (y ≫ pullback.snd _ _) ≫ f.left
      rw [Category.assoc, Category.assoc, pullback.condition]))
    refine ⟨a.left, pullback.hom_ext ?_ ?_⟩
    · rw [Category.assoc, pullback.diagonal_fst, Category.comp_id]; rfl
    · rw [Category.assoc, pullback.diagonal_snd, Category.comp_id, hab]; rfl
  have : IsIso (pullback.diagonal f.left) :=
    (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance, inferInstance⟩
  have : Mono f.left := (pullback.isIso_diagonal_iff f.left).mp inferInstance
  have : IsIso f.left := (isIso_iff_isOpenImmersion_and_surjective _).mpr
    ⟨IsOpenImmersion.of_flat_of_mono _, surj f h.2⟩
  have : IsIso ((Over.forget _).map f) := ‹IsIso f.left›
  exact isIso_of_reflects_iso f (Over.forget _)

lemma etaleTensor {S : Scheme.{u}} {A B C D : Over S} (a : A ⟶ B) (b : C ⟶ D)
    [Etale a.left] [Etale b.left] : Etale (a ⊗ₘ b).left :=
  MorphismProperty.pullbackMap (P := @Etale) ‹Etale a.left› ‹Etale b.left›
    (Over.w a).symm (Over.w b).symm

lemma etaleProduct {S : Scheme.{u}} (A B : Over S) [Etale A.hom] [Etale B.hom] :
    Etale (A ⊗ B).hom := by
  change Etale (pullback.fst A.hom B.hom ≫ A.hom)
  infer_instance

variable {G : CommGroupScheme (Spec (.of k))}

/-- Translation of an open subgroup by a family of origins over an étale scheme. -/
def translate (u : X ⟶ G.X) (i : Y ⟶ G.X) : X ⊗ Y ⟶ G.X :=
  (fst X Y ≫ u) * (snd X Y ≫ i)

lemma translate_etale (u : X ⟶ G.X) (i : Y ⟶ G.X) [Etale X.hom] [IsOpenImmersion i.left] :
    Etale (translate u i).left := by
  have he : translate u i = (𝟙 X ⊗ₘ i) ≫ (DominantHomFlat.shearLeft u).hom ≫ snd X G.X := by
    rw [translate, DominantHomFlat.shearLeft_hom_snd, MonObj.comp_mul,
      tensorHom_fst_assoc, tensorHom_snd, Category.id_comp]
  have : Etale (Over.Hom.left (𝟙 X)) := inferInstanceAs (Etale (𝟙 X.left))
  have := etaleTensor (𝟙 X) i
  have : IsIso (DominantHomFlat.shearLeft u).hom.left :=
    (Over.forget _).map_isIso (DominantHomFlat.shearLeft u).hom
  have : Etale (snd X G.X).left := inferInstanceAs (Etale (pullback.snd X.hom G.X.hom))
  rw [he, Over.comp_left, Over.comp_left]
  infer_instance

/-- An invariant étale projection with the right geometric fibres has the
same fibre description on every test scheme. -/
lemma allFibres [LocallyOfFiniteType G.X.hom] (L : DiscreteSubgroup k G)
    (q : G.X ⟶ Y) [Etale q.left]
    (hi : ∀ {T : Over (Spec (.of k))} (d : T ⟶ L.D.X) (x : T ⟶ G.X),
      ((d ≫ L.incl.hom.hom) * x) ≫ q = x ≫ q)
    (hg : ∀ x y : Test k ⟶ G.X, x ≫ q = y ≫ q →
      ∃ d : Test k ⟶ L.D.X, (d ≫ L.incl.hom.hom) * x = y)
    (T : Over (Spec (.of k))) (x y : T ⟶ G.X) :
    x ≫ q = y ≫ q ↔ ∃ d : T ⟶ L.D.X, (d ≫ L.incl.hom.hom) * x = y := by
  refine ⟨fun h => ?_, by rintro ⟨d, rfl⟩; exact (hi d x).symm⟩
  let a := fst L.D.X G.X
  let b := snd L.D.X G.X
  let F := pullback.lift b ((a ≫ L.incl.hom.hom) * b) (hi a b).symm
  have hf : F ≫ pullback.fst q q = b := pullback.lift_fst _ _ _
  have hs : F ≫ pullback.snd q q = (a ≫ L.incl.hom.hom) * b := pullback.lift_snd _ _ _
  have hp : Etale (pullback.fst q q).left :=
    MorphismProperty.of_isPullback (P := @Etale)
      ((IsPullback.of_hasPullback q q).map (Over.forget _)).flip ‹Etale q.left›
  have : LocallyOfFiniteType (pullback q q).hom := by
    rw [← Over.w (pullback.fst q q)]; infer_instance
  have : Etale (F.left ≫ (pullback.fst q q).left) := by
    rw [← Over.comp_left, hf]
    have := L.étale
    exact inferInstanceAs (Etale (pullback.snd L.D.X.hom G.X.hom))
  have : Etale F.left := Etale.of_comp _ (pullback.fst q q).left
  have : IsIso F := by
    apply iso
    constructor
    · intro p p' he
      have h₁ := congrArg (fun t => t ≫ pullback.fst q q) he
      have h₂ := congrArg (fun t => t ≫ pullback.snd q q) he
      simp only [Category.assoc, hf] at h₁
      simp only [Category.assoc, hs, MonObj.comp_mul, h₁] at h₂
      have := L.mono
      apply CartesianMonoidalCategory.hom_ext
      · apply (cancel_mono L.incl.hom.hom).mp
        rw [Category.assoc, Category.assoc]
        exact mul_right_cancel h₂
      · exact h₁
    · intro z
      obtain ⟨d, hd⟩ := hg (z ≫ pullback.fst q q) (z ≫ pullback.snd q q)
        (by rw [Category.assoc, Category.assoc, pullback.condition])
      refine ⟨lift d (z ≫ pullback.fst q q), pullback.hom_ext ?_ ?_⟩
      · rw [Category.assoc, hf]; exact lift_snd _ _
      · rw [Category.assoc, hs, MonObj.comp_mul]
        unfold a b
        rw [lift_fst_assoc, lift_snd, hd]
  let w := pullback.lift x y h ≫ inv F
  have hw : w ≫ F = pullback.lift x y h := by simp [w]
  refine ⟨w ≫ a, ?_⟩
  have hw' : w ≫ b = x := by rw [← hf, ← Category.assoc, hw, pullback.lift_fst]
  rw [← hw', Category.assoc, ← MonObj.comp_mul, ← hs, ← Category.assoc, hw, pullback.lift_snd]

end Langlands.Ngo.Counting.LatticeQuotient
