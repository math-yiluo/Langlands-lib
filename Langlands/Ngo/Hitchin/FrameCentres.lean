import Langlands.Ngo.EtaleTwist
import Langlands.Ngo.Hitchin.FramedFibre
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! # Distinctness and coverage of translated frame centres -/

noncomputable section
universe u v w
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite IsLocalRing
open Langlands.GroupScheme
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Langlands.Ngo.Hitchin.FramedFibre

variable {B : Scheme.{u}} {X : Over B} {R : Over X.left} {H : GroupScheme X.left}
    {W : Type v} [Group W] {Θ : Type w} [Group Θ] {φ : Θ →* MulAut W}
    {ρ : EtaleRightTorsor X.left Θ} (s : ρ.F.obj (op R)) (F : DeckSections R H φ)
    (hs : ∀ Z : Over X.left, Function.Bijective fun f : Z ⟶ R => ρ.F.map f.op s)
    (ht : ∀ θ : Θ, ρ.F.map (F.deck θ).asIso.hom.op s =
      ρ.act s (LocallyConstant.const R.left θ⁻¹))
    {Ω : Type u} [Field Ω] {b : Spec (.of Ω) ⟶ B}

include hs ht in
private lemma frame_orbit {a : Spec (.of Ω) ⟶ X.left} (f g : Over.mk a ⟶ R) :
    ∃! θ : Θ, f ≫ (F.deck θ⁻¹).asIso.hom = g := by
  have h (θ : Θ) : f ≫ (F.deck θ⁻¹).asIso.hom = g ↔
      ρ.act (ρ.F.map f.op s) (LocallyConstant.const _ θ) = ρ.F.map g.op s := by
    rw [← (hs (Over.mk a)).injective.eq_iff]
    dsimp only
    rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, ht, ρ.restrict_act, inv_inv]
    rfl
  obtain ⟨d, hd, hu⟩ := ρ.simply_transitive (ρ.F.map f.op s) (ρ.F.map g.op s)
  have ed : LocallyConstant.const (Over.mk a).left (d (closedPoint Ω)) = d := by
    ext x
    exact congrArg d (Subsingleton.elim (α := PrimeSpectrum Ω) _ _)
  refine ⟨d (closedPoint Ω), (h _).2 (by rw [ed, hd]), fun θ e => ?_⟩
  exact congrArg (fun t : LocallyConstant (Over.mk a).left Θ => t (closedPoint Ω))
    (hu _ ((h θ).1 e))

include hs ht in
private lemma lift_orbit (f g : Spec (.of Ω) ⟶ (splittingCover X R (Over.mk b)).left)
    (e : f ≫ (splittingCover X R (Over.mk b)).hom = g ≫ (splittingCover X R (Over.mk b)).hom) :
    ∃! θ : Θ, f ≫ translation X F (Over.mk b) θ⁻¹ = g := by
  let r := (splittingCover X R (Over.mk b)).hom
  let t := pullback.fst R.hom (family X (Over.mk b)).hom
  let a := (g ≫ r) ≫ (family X (Over.mk b)).hom
  let u : Over.mk a ⟶ R := Over.homMk (f ≫ t) (by
    change (f ≫ t) ≫ R.hom = (g ≫ r) ≫ _
    rw [← e, Category.assoc, Category.assoc, pullback.condition]
    rfl)
  let v : Over.mk a ⟶ R := Over.homMk (g ≫ t) (by
    change (g ≫ t) ≫ R.hom = (g ≫ r) ≫ _
    rw [Category.assoc, Category.assoc, pullback.condition]
    rfl)
  obtain ⟨θ, hθ, hu⟩ := frame_orbit s F hs ht u v
  refine ⟨θ, ?_, fun η hη => hu η ?_⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, translation_frame, ← Category.assoc]
      exact congrArg (fun m => m.left) hθ
    · change (f ≫ translation X F (Over.mk b) θ⁻¹) ≫ r = g ≫ r
      rw [Category.assoc, translation_base, e]
  · apply Over.OverMorphism.ext
    change (f ≫ t) ≫ (F.deck η⁻¹).asIso.hom.left = g ≫ t
    rw [Category.assoc, ← translation_frame, ← Category.assoc, hη]

abbrev curveMap (X : Over B) (R : Over X.left) (b : Spec (.of Ω) ⟶ B) :
    (splittingCover X R (Over.mk b)).left ⟶ Spec (.of Ω) :=
  (splittingCover X R (Over.mk b)).hom ≫ projection X (Over.mk b)

abbrev underlying (X : Over B) (R : Over X.left) (b : Spec (.of Ω) ⟶ B) :=
  (splittingCover X R (Over.mk b)).hom ≫ (family X (Over.mk b)).hom

include hs ht in
/-- For every finite set of closed points upstairs there is a finite set on the
base curve such that, on any finite enlargement, translating one frame per
point gives distinct closed centres which cover the original set. -/
theorem frame_centres [IsAlgClosed Ω] [LocallyOfFiniteType (curveMap X R b)]
    (T : Set (splittingCover X R (Over.mk b)).left) (hT : T.Finite)
    (hc : ∀ t ∈ T, IsClosed ({t} : Set (splittingCover X R (Over.mk b)).left)) :
    ∃ J : Finset (Over.mk b ⟶ X), ∀ I : Finset (Over.mk b ⟶ X), J ⊆ I →
      ∀ f : I → (Spec (.of Ω) ⟶ (splittingCover X R (Over.mk b)).left),
      (∀ i, f i ≫ curveMap X R b = 𝟙 _) → (∀ i, f i ≫ underlying X R b = i.val.left) →
      let x := fun j : I × Θ => (f j.1 ≫ translation X F (Over.mk b) j.2⁻¹) (closedPoint Ω)
      Function.Injective x ∧ (∀ j, IsClosed ({x j} : Set (splittingCover X R (Over.mk b)).left)) ∧
        T ⊆ Set.range x := by
  classical
  let r := (splittingCover X R (Over.mk b)).hom
  let p := curveMap X R b
  let g (z : T) := pointOfClosedPoint p z.val (hc _ z.property)
  have hg (z : T) : g z ≫ p = 𝟙 _ := pointOfClosedPoint_comp ..
  let a (z : T) : Over.mk b ⟶ X := Over.homMk (g z ≫ underlying X R b) (by
    change (g z ≫ r ≫ pullback.snd b X.hom) ≫ X.hom = b
    rw [Category.assoc, Category.assoc, ← pullback.condition, ← Category.assoc r,
      ← Category.assoc]
    change (g z ≫ p) ≫ b = b
    rw [hg, Category.id_comp])
  have := hT.fintype
  refine ⟨Finset.univ.image a, ?_⟩
  intro I hI f hp ha x
  let l (i : I) (θ : Θ) := f i ≫ translation X F (Over.mk b) θ⁻¹
  have hl (i : I) (θ : Θ) : l i θ ≫ p = 𝟙 _ := by
    unfold l p curveMap
    rw [Category.assoc, ← Category.assoc (translation ..), translation_base, hp]
  have hb (i : I) (θ : Θ) : l i θ ≫ underlying X R b = i.val.left := by
    unfold l underlying
    rw [Category.assoc, ← Category.assoc (translation ..), translation_base, ha]
  refine ⟨?_, fun j => (pointEquivClosedPoint p ⟨l j.1 j.2, hl _ _⟩).property, ?_⟩
  · rintro ⟨i, θ⟩ ⟨j, η⟩ he
    have e := ext_of_apply_closedPoint_eq p (hl i θ) (hl j η) he
    have hij : i = j := Subtype.ext (Over.OverMorphism.ext (by rw [← hb i θ, e, hb]))
    subst j
    have hr : f i ≫ r = l i η ≫ r := by unfold l; rw [Category.assoc, translation_base]
    exact Prod.ext rfl ((lift_orbit s F hs ht (f i) (l i η) hr).unique e rfl)
  · intro z hz
    let t : T := ⟨z, hz⟩
    let i : I := ⟨a t, hI (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
    have hr : f i ≫ r = g t ≫ r := by
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, hp, hg]
      · rw [Category.assoc, Category.assoc]
        exact ha i
    obtain ⟨θ, hθ, _⟩ := lift_orbit s F hs ht (f i) (g t) hr
    refine ⟨(i, θ), ?_⟩
    change (f i ≫ translation X F (Over.mk b) θ⁻¹) (closedPoint Ω) = z
    rw [hθ]
    exact pointOfClosedPoint_apply ..

end Langlands.Ngo.Hitchin.FramedFibre
