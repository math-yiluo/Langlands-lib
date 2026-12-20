import Langlands.GroupScheme.Loop.FramedScalars
import Langlands.GroupScheme.Loop.SpringerSpecialization
import Langlands.GroupScheme.TorsorSectionPatchBaseChange

/-! # Coefficient change for the affine Springer section condition -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
universe u

namespace Langlands.GroupScheme.Loop.DiscScalars

open FppfTorsor FppfTorsor.QuotientObject SpringerDatum

section Comparison

variable {S T U D : Scheme.{u}}

private theorem compose_smul {G H J : GroupScheme D} {V W Z : Over D}
    [ModObj G.X V] [ModObj H.X W] [ModObj J.X Z]
    (e : G ≅ J) (f : H ≅ J) (i : V ≅ Z) (j : W ≅ Z)
    (hi : ∀ (R : Over D) (g : R ⟶ J.X) (v : R ⟶ V),
      ((g ≫ e.inv.hom.hom) • v) ≫ i.hom = g • (v ≫ i.hom))
    (hj : ∀ (R : Over D) (g : R ⟶ J.X) (w : R ⟶ W),
      ((g ≫ f.inv.hom.hom) • w) ≫ j.hom = g • (w ≫ j.hom))
    (R : Over D) (h : R ⟶ H.X) (v : R ⟶ V) :
    ((h ≫ (e ≪≫ f.symm).inv.hom.hom) • v) ≫ (i ≪≫ j.symm).hom =
      h • (v ≫ (i ≪≫ j.symm).hom) := by
  have hf : f.hom.hom.hom ≫ f.inv.hom.hom = 𝟙 H.X :=
    ((Grp.forget (Over D)).mapIso f).hom_inv_id
  have h' := hj R (h ≫ f.hom.hom.hom) (v ≫ i.hom ≫ j.inv)
  rw [Category.assoc h, hf, Category.comp_id, Category.assoc v, Category.assoc i.hom,
    j.inv_hom_id, Category.comp_id] at h'
  apply (cancel_mono j.hom).mp
  change ((h ≫ f.hom.hom.hom ≫ e.inv.hom.hom) • v) ≫ (i.hom ≫ j.inv) ≫ j.hom = _
  rw [Category.assoc i.hom, j.inv_hom_id, Category.comp_id, ← Category.assoc h, hi]
  exact h'.symm

variable {G : GroupScheme S} (V : Over S) [ModObj G.X V]
  (a : T ⟶ S) (b : U ⟶ S) (x : D ⟶ T) (y : D ⟶ U) (h : x ≫ a = y ≫ b)

attribute [local instance] TwistBaseChange.action

/-- Transport sections of associated bundles for the two factorizations of the same map. -/
def sections (P : FppfTorsor ((baseChange x).obj ((baseChange a).obj G))) :
    P.SectionMap ((Over.pullback a).obj V) ≃
      (P.changeGroup (comparison G a b x y h)).SectionMap ((Over.pullback b).obj V) :=
  EquivariantMap.transportEquiv _ _ (comparison G a b x y h)
    (targetComparison V a x _ h ≪≫ (targetComparison V b y _ rfl).symm)
    (compose_smul (Descent.pullbackComparison a x _ h G) (Descent.pullbackComparison b y _ rfl G)
      _ _ (targetComparison_smul G V a x _ h) (targetComparison_smul G V b y _ rfl)) P

theorem sections_fst (P : FppfTorsor ((baseChange x).obj ((baseChange a).obj G)))
    (z : P.SectionMap ((Over.pullback a).obj V)) :
    (sections V a b x y h P z).hom.left ≫ pullback.fst ((Over.pullback b).obj V).hom y ≫
        pullback.fst V.hom b =
      z.hom.left ≫ pullback.fst ((Over.pullback a).obj V).hom x ≫ pullback.fst V.hom a := by
  let i := targetComparison V a x _ h
  let j := targetComparison V b y _ rfl
  have e : j.inv.left ≫ j.hom.left = 𝟙 _ := congrArg Over.Hom.left j.inv_hom_id
  change (z.hom.left ≫ i.hom.left ≫ j.inv.left) ≫ _ = _
  rw [← targetComparison_fst V b y _ rfl, ← targetComparison_fst V a x _ h]
  change (z.hom.left ≫ i.hom.left ≫ j.inv.left) ≫ j.hom.left ≫ _ = z.hom.left ≫ i.hom.left ≫ _
  rw [Category.assoc, Category.assoc, ← Category.assoc j.inv.left, e, Category.id_comp]

end Comparison

variable {S : Scheme.{u}} {G : GroupScheme S} {V : Over S} (b : SchemeAction G V)
  {k K : Type u} [CommRing k] [CommRing K] [Algebra k K]
  {r : Spec (CommRingCat.of (PowerSeries k)) ⟶ S}
  {s : Spec (CommRingCat.of (PowerSeries K)) ⟶ S}

attribute [local instance] TwistBaseChange.action

private theorem frame_iff {L : CommRingCat.{u}} {t : Spec (CommRingCat.of (PowerSeries L)) ⟶ S}
    (σ : Over.mk t ⟶ V) (U : V.left.Opens) {A : CommAlgCat.{u} L}
    (p : Framed ((baseChange t).obj G) A) (z : p.P.SectionMap (specialize b t σ U).V) :
    SectionMap.value z p.frame = toUnit _ ≫ (specialize b t σ U).gamma ↔
      p.frame.left ≫ z.hom.left ≫ pullback.fst ((Over.pullback t).obj V).hom (discSpec A).hom ≫
        pullback.fst V.hom t = (puncture A).left ≫ (discSpec A).hom ≫ σ.left := by
  rw [← (TwistBaseChange.point t V _).injective.eq_iff, point_specialize b σ U]
  have e : (TwistBaseChange.point t V _ (SectionMap.value z p.frame)).left =
      p.frame.left ≫ z.hom.left ≫ pullback.fst ((Over.pullback t).obj V).hom (discSpec A).hom ≫
        pullback.fst V.hom t := by
    change (SectionMap.value z p.frame).left ≫ pullback.fst V.hom t = _
    rw [SectionMap.value_left, Category.assoc, Category.assoc]
    rfl
  rw [← e, ← Category.assoc (puncture A).left]
  exact ⟨fun w => congrArg Over.Hom.left w, fun w => Over.OverMorphism.ext w⟩

variable (h : coeff k K ≫ r = s) {σ : Over.mk r ⟶ V} {τ : Over.mk s ⟶ V}
  (hσ : coeff k K ≫ σ.left = τ.left) (U : V.left.Opens)
  (A : CommAlgCat.{u} (CommRingCat.of K))

set_option maxHeartbeats 350000 in
/-- The coefficient comparison preserves the prescribed section on the punctured disc. -/
def sectionEquiv (hσ : coeff k K ≫ σ.left = τ.left)
    (p : Framed (k := CommRingCat.of K) ((baseChange s).obj G) A) :
    (specialize (k := CommRingCat.of K) b s τ U).Sections p ≃
      (specialize (k := CommRingCat.of k) b r σ U).Sections (framed G h A p) := by
  letI : ModObj G.X V := b
  let e := sections (G := G) (S := S) (D := (discSpec A).left) V s r (discSpec A).hom
    (discSpec ((AffineWeil.restrictScalars k K).obj A)).hom (disc_comp h A) p.P
  unfold Sections
  refine Equiv.subtypeEquiv e ?_
  intro z
  refine (frame_iff (L := CommRingCat.of K) (t := s) (A := A) b τ U p z).trans
    (Iff.trans ?_ (frame_iff (L := CommRingCat.of k) (t := r)
      (A := (AffineWeil.restrictScalars k K).obj A) b σ U (framed G h A p) (e z)).symm)
  have e' := sections_fst (G := G) V s r (discSpec A).hom
    (discSpec ((AffineWeil.restrictScalars k K).obj A)).hom (disc_comp h A) p.P z
  have d : (discSpec A).hom ≫ τ.left =
      (discSpec ((AffineWeil.restrictScalars k K).obj A)).hom ≫ σ.left := by
    rw [← hσ, ← Category.assoc, disc_coeff k A]
  exact iff_of_eq (congrArg₂ Eq (congrArg (fun f => p.frame.left ≫ f) e'.symm)
    (congrArg (fun f => (puncture A).left ≫ f) d))

include hσ in
theorem mem_iff (p : Grassmannian (k := CommRingCat.of K) ((baseChange s).obj G) A) :
    p ∈ (specialize (k := CommRingCat.of K) b s τ U).fibre.obj A ↔
      equiv G h A p ∈ (specialize (k := CommRingCat.of k) b r σ U).fibre.obj
        ((AffineWeil.restrictScalars k K).obj A) := by
  obtain ⟨p⟩ := p
  exact (mem_fibre_iff _ p).trans ((sectionEquiv b h U A hσ p).nonempty_congr.trans
    (mem_fibre_iff _ (framed G h A p)).symm)

include hσ in
/-- Coefficient extension for the affine Springer functor. -/
def springerIso : (specialize (k := CommRingCat.of K) b s τ U).fibre.toFunctor ≅
    AffineWeil.restrictScalars k K ⋙
      (specialize (k := CommRingCat.of k) b r σ U).fibre.toFunctor :=
  NatIso.ofComponents (fun A =>
    (Equiv.subtypeEquiv (equiv G h A) (mem_iff b h hσ U A)).toIso) (by
    intro A B f
    ext p
    exact Subtype.ext (equiv_map G h f p.val).symm)

end Langlands.GroupScheme.Loop.DiscScalars
