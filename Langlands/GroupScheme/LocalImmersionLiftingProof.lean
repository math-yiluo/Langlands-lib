import Langlands.GroupScheme.LocalImmersionLifting
import Langlands.GroupScheme.Dynamic.ClosedSubgroup
import Mathlib.RingTheory.DualNumber

/-! # Detecting lifts of local points along immersions -/

noncomputable section
namespace Langlands.GroupScheme

open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

private theorem liftLocalSpec {X Y : Scheme.{u}} (i : X ⟶ Y) [IsImmersion i]
    {O K κ : CommRingCat.{u}} [IsLocalRing O] [IsLocalRing κ]
    (f : O ⟶ K) (hf : Function.Injective f) (g : O ⟶ κ) [IsLocalHom g.hom]
    (s : Spec O ⟶ Y) (t : Spec K ⟶ X) (ht : t ≫ i = Spec.map f ≫ s)
    (v : Spec κ ⟶ X) (hv : v ≫ i = Spec.map g ≫ s) :
    ∃ w : Spec O ⟶ X, w ≫ i = s := by
  obtain ⟨Z, j, l, hj, hl, rfl⟩ := IsImmersion.isImmersion_iff_exists.mp (inferInstance : IsImmersion i)
  have hc : s (IsLocalRing.closedPoint O) ∈ Set.range l := by
    refine ⟨(v ≫ j) (IsLocalRing.closedPoint κ), ?_⟩
    rw [← Scheme.Hom.comp_apply, Category.assoc, hv, Scheme.Hom.comp_apply, Spec_closedPoint]
  have hr : Set.range s ⊆ Set.range l := by
    rintro _ ⟨p, rfl⟩
    exact ((IsLocalRing.specializes_closedPoint p).map s.continuous).mem_open
      (IsOpenImmersion.isOpen_range l) hc
  let a := IsOpenImmersion.lift l s hr
  have ha : a ≫ l = s := IsOpenImmersion.lift_fac _ _ _
  have hta : t ≫ j = Spec.map f ≫ a := by
    rw [← cancel_mono l, Category.assoc, ht, Category.assoc, ha]
  have : IsSchemeTheoreticallyDominant (Spec.map f) := isSchemeTheoreticallyDominant_specMap hf
  obtain ⟨w, hw⟩ := exists_lift_of_isSchemeTheoreticallyDominant j a (Spec.map f) t hta
  exact ⟨w, by rw [← Category.assoc, hw, ha]⟩

private theorem liftLocalPoint {R : CommRingCat.{u}} {N H : GroupScheme (Spec R)} (i : N ⟶ H)
    [IsImmersion i.hom.hom.left] {O K : Type u} [CommRing O] [IsLocalRing O]
    [CommRing K] [Algebra R O] [Algebra R K] (f : O →ₐ[R] K) (hf : Function.Injective f)
    {κ : Type u} [CommRing κ] [IsLocalRing κ] [Algebra R κ]
    (g : O →ₐ[R] κ) [IsLocalHom g.toRingHom] (s : Lie.AffinePoints H O)
    (ht : ∃ t : Lie.AffinePoints N K, t ≫ i.hom.hom = Lie.affineMap H f s)
    (hv : ∃ v : Lie.AffinePoints N κ, v ≫ i.hom.hom = Lie.affineMap H g s) :
    ∃ w : Lie.AffinePoints N O, w ≫ i.hom.hom = s := by
  obtain ⟨t, ht⟩ := ht
  obtain ⟨v, hv⟩ := hv
  obtain ⟨w, hw⟩ := liftLocalSpec i.hom.hom.left (CommRingCat.ofHom f.toRingHom) hf
    (CommRingCat.ofHom g.toRingHom) s.left t.left (congrArg Over.Hom.left ht)
    v.left (congrArg Over.Hom.left hv)
  refine ⟨Over.homMk w ?_, Over.OverMorphism.ext hw⟩
  rw [← Over.w i.hom.hom, ← Category.assoc, hw, Over.w s]

/-- Detect local lifts using injective and local coefficient changes, and
apply this test to the dual numbers with their augmentation. -/
theorem localImmersionLifting : LocalImmersionLiftingStatement.{u} := by
  intro R N H i hi O K _ _ _ _ _ f hf
  constructor
  · intro κ _ _ _ g _ s
    exact liftLocalPoint i f hf g s
  intro hN hH s ht
  obtain ⟨t, ht⟩ := ht
  let d := GeneralLinear.DualNumber.coefficientAlgMap f
  have hd : Function.Injective d := by
    intro a b hab
    exact TrivSqZeroExt.ext (hf (congrArg TrivSqZeroExt.fst hab))
      (hf (congrArg TrivSqZeroExt.snd hab))
  let : IsLocalRing (DualNumber O) := {
    isUnit_or_isUnit_of_add_one := fun h => by
      have h' := congrArg TrivSqZeroExt.fst h
      change _ + _ = (1 : O) at h'
      exact (IsLocalRing.isUnit_or_isUnit_of_add_one h').imp
        TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr }
  let g := TrivSqZeroExt.fstHom R O O
  let : IsLocalHom g.toRingHom := ⟨fun _ h => TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr h⟩
  have hs : Lie.affineMap H g s.toMul.val = 1 := s.toMul.property
  obtain ⟨w, hw⟩ := liftLocalPoint i d hd g s.toMul.val
    ⟨t.toMul.val, congrArg (fun z => z.toMul.val) ht⟩ ⟨1, by rw [hs, MonObj.one_comp]⟩
  have hw₁ : Lie.reduction N w = 1 := by
    let : Mono i.hom.hom := Over.mono_of_mono_left i.hom.hom
    rw [← cancel_mono i.hom.hom, MonObj.one_comp]
    change Lie.affineMap H g (w ≫ i.hom.hom) = 1
    rwa [hw]
  refine ⟨Additive.ofMul ⟨w, hw₁⟩, Additive.toMul.injective (Subtype.ext ?_)⟩
  exact hw

end Langlands.GroupScheme
