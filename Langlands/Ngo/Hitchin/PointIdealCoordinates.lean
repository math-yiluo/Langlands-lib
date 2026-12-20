import Langlands.Ngo.Hitchin.MovingPointIdeal
import WeilConjectures.AlgebraicGeometry.Curve.RiemannRoch
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! # The degree coordinates of moving point ideals -/

noncomputable section
universe u
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open Langlands.AlgebraicGeometry.Picard

namespace Langlands.Ngo.Hitchin.Multidegree

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

open Scheme.IdealSheafData
variable {k : Type u} [Field k] (Y : Over (Spec (.of k)))
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
local notation "Pic" => Langlands.AlgebraicGeometry.Picard.Group

private lemma point_ideal_degree {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
    [IsIntegral X] [IsProper p] [SmoothOfRelativeDimension 1 p]
    (hd : topologicalKrullDim X ≤ 1) (x : Spec (.of k) ⟶ X) (hx : x ≫ p = 𝟙 _) :
    ∃ h : x.ker.IsInvertible, degreeHom p hd (idealClass h) = -1 := by
  let : X.Over (Spec (.of k)) := ⟨p⟩
  let z : (X ↘ Spec (.of k)).fieldPoints k := ⟨x, hx.trans (by
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id])⟩
  have : SmoothOfRelativeDimension 1 (X ↘ Spec (.of k)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 p)
  have : IsProper (X ↘ Spec (.of k)) := inferInstanceAs (IsProper p)
  have h : x.ker.IsInvertible := Scheme.Hom.isInvertible_ker_fieldPoints z
  have := h.isInvertible_toModules
  exact ⟨h, (degreeHom_moduleClass p hd x.ker.toModules).trans
    (Scheme.degree_toModules_ker_fieldPoints z)⟩

private lemma point_square {X B T : Scheme.{u}} (i : X ⟶ B) (U : B.Opens)
    [Mono (i ∣_ U)] (s : T ⟶ (i ⁻¹ᵁ U).toScheme) :
    IsPullback (𝟙 T) (s ≫ (i ⁻¹ᵁ U).ι) (s ≫ (i ⁻¹ᵁ U).ι ≫ i) i := by
  have h : IsPullback (𝟙 T) s (s ≫ i ∣_ U) (i ∣_ U) :=
    IsPullback.of_horiz_isIso_mono ⟨by rw [Category.id_comp]⟩
  simpa only [Category.assoc, morphismRestrict_ι] using h.paste_vert (isPullback_morphismRestrict i U)

private lemma off_image {B X T : Scheme.{u}} {x : T ⟶ B} [IsClosedImmersion x]
    (h : x.ker.IsInvertible) (f : X ⟶ B) (he : ∀ a b, f a ≠ x b) :
    Group.pullback f (idealClass h) = 0 := by
  have ht : x.ker.comap f = ⊤ := by
    apply (support_eq_bot_iff _).mp
    rw [support_comap]
    ext a
    change f a ∈ (x.ker.support : Set B) ↔ False
    rw [Scheme.Hom.support_ker, x.isClosedEmbedding.isClosed_range.closure_eq]
    exact iff_false_intro fun ⟨b, hb⟩ => he a b hb.symm
  have h' : (x.ker.comap f).IsInvertible := ht.symm ▸ isInvertible_top
  exact (idealClass_pullback h f h').trans
    ((idealClass_congr h' isInvertible_top ht).trans idealClass_top)

private lemma lift_closed [IsAlgClosed k] [LocallyOfFiniteType Y.hom]
    (V : Over (Spec (.of k))) (j : V.left ⟶ Y.left) [IsOpenImmersion j]
    (hj : j ≫ Y.hom = V.hom) (x : Y.left) (h : x ∈ Set.range j) (hx : IsClosed {x}) :
    ∃ s : pt ⟶ V, (s.left ≫ j).ker = vanishingIdeal (X := Y.left) ⟨{x}, hx⟩ := by
  let q := pointOfClosedPoint Y.hom x hx
  have hr : Set.range q = {x} := Set.range_eq_singleton_iff.mpr (pointOfClosedPoint_apply _ _ _)
  have hs : Set.range q ⊆ Set.range j := hr ▸ Set.singleton_subset_iff.mpr h
  let r := IsOpenImmersion.lift j q hs
  have he : r ≫ j = q := IsOpenImmersion.lift_fac _ _ _
  have hw : r ≫ V.hom = 𝟙 (Spec (.of k)) := by
    rw [← hj, ← Category.assoc, he]
    exact pointOfClosedPoint_comp _ _ _
  refine ⟨Over.homMk r hw, ?_⟩
  change (r ≫ j).ker = _
  rw [he, ← map_bot, ← Scheme.nilradical_eq_bot, ← vanishingIdeal_top, map_vanishingIdeal]
  congr 1
  ext1
  rw [Closeds.coe_closure, Closeds.coe_top, Set.image_univ, hr, hx.closure_eq]
  rfl

/-- A Picard class realizing a common class of the closed point ideals
in `U` on the image of `i`, together with its pullback properties. -/
structure PointGenerator {X : Scheme.{u}} (i : X ⟶ Y.left) [IsIntegral X]
    [IsProper (i ≫ Y.hom)] (hd : topologicalKrullDim X ≤ 1) (U : Y.left.Opens) where
  val : Pic Y.left
  degree : componentDegree Y i hd (lineClass Y val) = -1
  away : ∀ (T : Scheme.{u}) (f : T ⟶ Y.left), (∀ t, f t ∈ U → f t ∉ Set.range i) →
    Group.pullback f val = 0
  point : ∀ x ∈ U, x ∈ Set.range i → ∀ hx : IsClosed {x},
    ∃ h : (vanishingIdeal (X := Y.left) ⟨{x}, hx⟩).IsInvertible,
      lineClass Y (idealClass h) = lineClass Y val

variable [IsAlgClosed k] [IsProper Y.hom]

/-- A smooth proper integral curve mapping to `Y` through an open immersion over `U`
gives a single point class there. Its pullback has degree `-1` on the curve, and
it pulls back trivially along every map missing the open image. -/
def chartClass {X : Scheme.{u}} (i : X ⟶ Y.left) [IsIntegral X] [IsProper (i ≫ Y.hom)]
    [SmoothOfRelativeDimension 1 (i ≫ Y.hom)] (hd : topologicalKrullDim X ≤ 1)
    (U : Y.left.Opens) [IsOpenImmersion (i ∣_ U)] (hne : Nonempty (i ⁻¹ᵁ U).toScheme) :
    PointGenerator Y i hd U := by
  let W := i ⁻¹ᵁ U
  let V := Over.mk (W.ι ≫ i ≫ Y.hom)
  let j : V.left ⟶ Y.left := W.ι ≫ i
  have hj : j ≫ Y.hom = V.hom := Category.assoc _ _ _
  have : IsOpenImmersion j := by
    change IsOpenImmersion ((i ⁻¹ᵁ U).ι ≫ i)
    rw [← morphismRestrict_ι]
    infer_instance
  have : SmoothOfRelativeDimension 1 V.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (W.ι ≫ i ≫ Y.hom))
  have : IrreducibleSpace V.left := W.ι.isOpenEmbedding.irreducibleSpace
  have : Smooth V.hom := SmoothOfRelativeDimension.smooth 1 V.hom
  have : JacobsonSpace V.left := LocallyOfFiniteType.jacobsonSpace V.hom
  have hclosed := nonempty_inter_closedPoints (Set.univ_nonempty (α := V.left))
    isClosed_univ.isLocallyClosed
  let v := hclosed.choose
  have hv : IsClosed {v} := hclosed.choose_spec.2
  let s : pt ⟶ V := Over.homMk (pointOfClosedPoint V.hom v hv)
    (pointOfClosedPoint_comp _ _ _)
  let h := pointInvertible Y V j hj s
  have : IsClosedImmersion ((s.left ≫ j) ≫ Y.hom) := by
    rw [Category.assoc, hj, Over.w]
    exact inferInstanceAs (IsClosedImmersion (𝟙 (Spec (.of k))))
  have := IsClosedImmersion.of_comp (s.left ≫ j) Y.hom
  refine ⟨idealClass h, ?_, ?_, ?_⟩
  · have he : (s.left ≫ j).ker.comap i = (s.left ≫ W.ι).ker :=
      ker_comap (point_square i U s.left)
    obtain ⟨hi, hd'⟩ := point_ideal_degree (i ≫ Y.hom) hd (s.left ≫ W.ι)
      (by rw [Category.assoc]; exact Over.w s)
    have hi' : ((s.left ≫ j).ker.comap i).IsInvertible := he.symm ▸ hi
    rw [componentDegree_apply, idealClass_pullback h i hi', idealClass_congr hi' hi he, hd']
  · intro T f hf
    refine off_image h f ?_
    intro a b he
    have hu : (s.left ≫ j) b ∈ U := (s.left b).property
    exact hf a (he.symm ▸ hu) ⟨W.ι (s.left b), he.symm⟩
  · intro x hx hr hc
    have hxj : x ∈ Set.range j := by
      obtain ⟨z, rfl⟩ := hr
      exact ⟨⟨z, hx⟩, rfl⟩
    obtain ⟨t, ht⟩ := lift_closed Y V j hj x hxj hc
    rw [← ht]
    exact ⟨pointInvertible Y V j hj t, pointClass_eq Y V j hj t s⟩

end Langlands.Ngo.Hitchin.Multidegree
