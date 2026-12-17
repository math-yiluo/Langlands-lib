import Langlands.Ngo.Hitchin.PointedTorsor

/-! # The pointed parameter scheme as an étale Weyl torsor: proof

This module proves `Langlands.Ngo.Hitchin.PointedTorsorStatement`, the torsor and étaleness
assertions about the pointed parameter scheme of Ngô, *Le lemme fondamental pour les algèbres
de Lie*, §5.3.1.

The pointed scheme `pointedBase X rs a π x` over the open `regularAt X rs a x` is the base change
of `π` along the marked characteristic (`pointed_toral_isPullback`). Finiteness and
surjectivity are inherited by base change. The marked characteristic takes values in `rs`, so
the same square is a base change of `π ∣_ rs`, which gives étaleness. The torsor assertion is
checked on points of every test scheme (`ModObj.isIso_leftSMul_iff`): the action transported by
`pointedToralIso` is the pulled back action on `InvariantPullback.cover`, whose points are
determined by their component in `T`, and `SimplyTransitiveOver` applies to those components.
The two maps forgetting the lift are composites of the étale surjection onto `regularAt X rs a x`
with open immersions.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Ngo.Hitchin.PointedTorsorProof

variable {B : Scheme.{u}} (X : Over B) {A : Over B} {T C : Over X.left}
    (rs : C.left.Opens) (a : Parameter X C A) (π : T ⟶ C) (x : A ⟶ X)

/-- On the open where the mark is regular, the marked characteristic lies in `rs`. -/
theorem markedCharacteristic_mem (p : (regularAt X rs a x).toScheme) :
    (markedCharacteristic X rs a x).left p ∈ rs :=
  p.2

/-- The image of the marked characteristic is contained in `rs`. -/
theorem range_markedCharacteristic_subset :
    Set.range (markedCharacteristic X rs a x).left ⊆ (rs : Set C.left) := by
  rintro _ ⟨p, rfl⟩
  exact markedCharacteristic_mem X rs a x p

/-- If `π` is étale over `rs`, the pointed scheme is étale over the regular-at-the-mark open:
it is a base change of `π ∣_ rs` along the marked characteristic, which factors through `rs`. -/
theorem etale_pointedBase [Etale (π.left ∣_ rs)] : Etale (pointedBase X rs a π x).hom := by
  let m : (regularAt X rs a x).toScheme ⟶ rs.toScheme :=
    IsOpenImmersion.lift rs.ι (markedCharacteristic X rs a x).left (by
      rw [Scheme.Opens.range_ι]; exact range_markedCharacteristic_subset X rs a x)
  have hm : m ≫ rs.ι = regularMark X rs a x ≫ a.left := IsOpenImmersion.lift_fac _ _ _
  have s := pointed_toral_isPullback X rs a π x
  rw [← hm] at s
  exact MorphismProperty.of_isPullback (P := @Etale)
    (IsPullback.of_right' s (isPullback_morphismRestrict π.left rs).flip) ‹_›

open SchemeAction SchemeAction.InvariantPullback

/-- The `T`-component of a point of the pulled back cover maps under `π` to the marked
characteristic of its image. -/
theorem project_comp_left {Z : Over (regularAt X rs a x).toScheme}
    (z : Z ⟶ cover π (markedCharacteristic X rs a x)) :
    (project π (markedCharacteristic X rs a x) z).left ≫ π.left =
      Z.hom ≫ (markedCharacteristic X rs a x).left := by
  change (z.left ≫ pullback.fst π.left _) ≫ π.left = _
  rw [Category.assoc, pullback.condition, ← Category.assoc]
  congr 1
  exact Over.w z

variable {W : GroupScheme X.left} (ρ : SchemeAction W T)

/-- The pulled back action on the base change of `π` along the marked characteristic is simply
transitive on the points of every test scheme over the regular-at-the-mark open. -/
theorem simplyTransitive_cover (hπ : ρ.IsInvariant π) (hρ : SimplyTransitiveOver X rs π ρ)
    {Z : Over (regularAt X rs a x).toScheme}
    (z z' : Z ⟶ cover π (markedCharacteristic X rs a x)) :
    ∃! g : Z ⟶ (markedWeyl X rs a x W).X,
      (ρ.invariantPullback π (markedCharacteristic X rs a x) hπ).act g z = z' := by
  have key := hρ ((Over.map (regularMarkedFamily X rs a x).hom).obj Z)
    (project π (markedCharacteristic X rs a x) z) (project π (markedCharacteristic X rs a x) z')
    (by
      apply Over.OverMorphism.ext
      simp only [Over.comp_left]
      rw [project_comp_left, project_comp_left])
    (by
      rw [project_comp_left]
      rintro _ ⟨r, rfl⟩
      rw [Scheme.Hom.comp_apply]
      exact markedCharacteristic_mem X rs a x _)
  have hiff : ∀ g : Z ⟶ (markedWeyl X rs a x W).X,
      (ρ.invariantPullback π (markedCharacteristic X rs a x) hπ).act g z = z' ↔
        ρ.act (baseChangePointsEquiv (regularMarkedFamily X rs a x).hom W Z g)
          (project π (markedCharacteristic X rs a x) z) =
            project π (markedCharacteristic X rs a x) z' := by
    intro g
    rw [← invariantPullback_act ρ π (markedCharacteristic X rs a x) hπ g z]
    exact (project_injective π (markedCharacteristic X rs a x)).eq_iff.symm
  exact (Equiv.existsUnique_congr
    (baseChangePointsEquiv (regularMarkedFamily X rs a x).hom W Z).toEquiv hiff).mpr key

/-- The action `pointedAction` on points: transport to the pulled back cover through
`pointedToralIso`, act there, and transport back. -/
theorem pointedAction_smul (hπ : ρ.IsInvariant π) {Z : Over (regularAt X rs a x).toScheme}
    (g : Z ⟶ (markedWeyl X rs a x W).X) (z : Z ⟶ pointedBase X rs a π x) :
    letI := pointedAction X rs a π x ρ hπ
    g • z = (ρ.invariantPullback π (markedCharacteristic X rs a x) hπ).act g
      (z ≫ (pointedToralIso X rs a π x).hom) ≫ (pointedToralIso X rs a π x).inv := by
  let _ := pointedAction X rs a π x ρ hπ
  rw [Hom.smul_def]
  simp [ModObj.ofIso_smul, SchemeAction.act, SchemeAction.hom]

/-- The shear map of the group at the mark acting on the pointed scheme is an isomorphism. -/
theorem isIso_leftSMul_pointed (hπ : ρ.IsInvariant π) (hρ : SimplyTransitiveOver X rs π ρ) :
    letI := pointedAction X rs a π x ρ hπ
    IsIso (ModObj.leftSMul (markedWeyl X rs a x W).X (pointedBase X rs a π x)) := by
  let _ := pointedAction X rs a π x ρ hπ
  rw [ModObj.isIso_leftSMul_iff]
  intro Z z z'
  refine (existsUnique_congr fun g => ?_).mpr
    (simplyTransitive_cover X rs a π x ρ hπ hρ (z ≫ (pointedToralIso X rs a π x).hom)
      (z' ≫ (pointedToralIso X rs a π x).hom))
  rw [pointedAction_smul, Iso.comp_inv_eq]

/-- Ngô §5.3.1: the pointed parameter scheme is a finite étale surjective torsor for the group
at the mark over the regular-at-the-mark open, and the map forgetting the lift is étale with
image that open and factors through the generically regular open. -/
theorem pointedTorsor : PointedTorsorStatement.{u} := by
  intro B X _ A T C π _ _ rs _ W _ _ ρ hπ hρ a x
  have hE : Etale (pointedBase X rs a π x).hom := etale_pointedBase X rs a π x
  have hS : Surjective (pointedBase X rs a π x).hom := by
    have : Surjective (cameralCover X π a).hom :=
      inferInstanceAs (Surjective (pullback.snd π.left a.left))
    exact inferInstanceAs
      (Surjective (pullback.snd (cameralCover X π a).hom (regularMark X rs a x)))
  refine ⟨?_, hE, hS, isIso_leftSMul_pointed X rs a π x ρ hπ hρ, ?_, ?_, ?_, ?_⟩
  · exact inferInstanceAs
      (IsFinite (pullback.snd (cameralCover X π a).hom (regularMark X rs a x)))
  · unfold forgetToRegular
    infer_instance
  · rw [forgetToRegular, Category.assoc, Scheme.homOfLE_ι]
  · infer_instance
  · rw [range_eq_range_of_surjective (forgetLift X rs a π x) (regularAt X rs a x).ι
      (pointedBase X rs a π x).hom rfl, Scheme.Opens.range_ι]

end Langlands.Ngo.Hitchin.PointedTorsorProof
