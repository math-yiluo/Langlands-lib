import Langlands.Endoscopy.MW.KDual
import Langlands.Endoscopy.MW.KTripletProof
import Langlands.Endoscopy.MW.DualComparisonProof

/-! # From pinned comparisons to the common twisted L-space -/

noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Geometric

namespace Langlands.Endoscopy.MW
open LocalDuality SemidirectProduct Ngo

attribute [local instance] componentAffine componentFiniteType geometricAffine

namespace KSpace.DualLift

section
variable {S : Scheme.{0}} {G H : GroupScheme S} (f : G ≅ H)

private def sections : (𝟙_ (Over S) ⟶ G.X) ≃* (𝟙_ (Over S) ⟶ H.X) where
  toFun x := x ≫ f.hom.hom.hom
  invFun y := y ≫ f.inv.hom.hom
  left_inv x := (Category.assoc _ _ _).trans
    ((congrArg (fun m : G ⟶ G => x ≫ m.hom.hom) f.hom_inv_id).trans (Category.comp_id _))
  right_inv x := (Category.assoc _ _ _).trans
    ((congrArg (fun m : H ⟶ H => x ≫ m.hom.hom) f.inv_hom_id).trans (Category.comp_id _))
  map_mul' _ _ := MonObj.mul_comp _ _ _

private theorem sections_intertwine {a : Aut G} {b : Aut H}
    (h : a.asIso ≪≫ f = f ≪≫ b.asIso) (x : 𝟙_ (Over S) ⟶ G.X) :
    sections f (onSections G a x) = onSections H b (sections f x) := by
  change (x ≫ a.asIso.hom.hom.hom) ≫ f.hom.hom.hom = (x ≫ f.hom.hom.hom) ≫ b.asIso.hom.hom.hom
  rw [Category.assoc, Category.assoc]
  exact congrArg (fun e : G ≅ H => x ≫ e.hom.hom.hom) h

private theorem inv_intertwine {a : Aut G} {b : Aut H}
    (h : a.asIso ≪≫ f = f ≪≫ b.asIso) : (a⁻¹).asIso ≪≫ f = f ≪≫ (b⁻¹).asIso := by
  have hh : a.asIso.hom ≫ f.hom = f.hom ≫ b.asIso.hom := congrArg Iso.hom h
  apply Iso.ext
  change a.asIso.inv ≫ f.hom = f.hom ≫ b.asIso.inv
  rw [Iso.inv_comp_eq, ← Category.assoc, hh, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end

variable {K : KSpace} {i j : K.family.Index}
  {p : ComponentPin (K.family.component i)} {q : ComponentPin (K.family.component j)}

theorem exists_lift (K : KSpace) (i j : K.family.Index)
    (p : ComponentPin (K.family.component i)) (q : ComponentPin (K.family.component j)) :
    Nonempty (K.DualLift i j p q) := by
  have hs := kPinned_spec.2 K j i q p
  obtain ⟨f, hf, _⟩ := ComparesDual.existsUnique (pinningDatum p) (pinningDatum q)
    (K.pinnedComparison j i q p) hs.2.2.2.2.2.1
  refine ⟨f, hf, SemidirectProduct.congr (sections f.groupIso) (MulEquiv.refl _) ?_,
    fun _ => rfl⟩
  intro w
  apply MulEquiv.ext
  intro x
  exact sections_intertwine f.groupIso (hf.intertwine
    (pinningStar p (realWeilProjection w)) (pinningStar q (realWeilProjection w))
    (hs.2.2.2.2.2.2.1 _)) x

theorem unique : Subsingleton (K.DualLift i j p q) := by
  constructor
  rintro ⟨f, hf, F, hF⟩ ⟨g, hg, G, hG⟩
  have h := hf.unique hg
  subst g
  have : F = G := MulEquiv.ext fun x => (hF x).trans (hG x).symm
  subst G
  rfl

variable (f : K.DualLift i j p q)

theorem comp {l} {r : ComponentPin (K.family.component l)}
    (g : K.DualLift j l q r) (h : K.DualLift i l p r) :
    h.pin = f.pin.trans g.pin ∧ h.equiv = f.equiv.trans g.equiv := by
  have H := f.compares.trans g.compares
  erw [← (kPinned_spec.2 K l j r q).2.2.2.1 i p] at H
  have hpin := h.compares.unique H
  refine ⟨hpin, MulEquiv.ext fun x => ?_⟩
  rw [MulEquiv.trans_apply, h.formula, f.formula, g.formula, hpin]
  exact congrArg (fun y => (⟨y, x.right⟩ : ComponentL r))
    (Category.assoc x.left f.pin.groupIso.hom.hom.hom g.pin.groupIso.hom.hom.hom).symm

theorem twist : (dualSchemeTwist p (K.θ i)).asIso ≪≫ f.pin.groupIso =
    f.pin.groupIso ≪≫ (dualSchemeTwist q (K.θ j)).asIso := by
  unfold dualSchemeTwist
  erw [map_inv, map_inv]
  exact inv_intertwine _ (f.compares.intertwine (pinnedTwist p (K.θ i)) (pinnedTwist q (K.θ j))
    (K.pinnedComparison_twist j i q p))

theorem onDual (s : DualPoints p) : f.equiv (inl s) = inl (s ≫ f.pin.groupIso.hom.hom.hom) :=
  f.formula _

theorem onWeil (w) : f.equiv (inr w) = inr w := by
  rw [f.formula]
  exact congrArg (fun y => (⟨y, w⟩ : ComponentL q)) (map_one (sections f.pin.groupIso))

variable {A : MulAut (ComponentL p)} {B : MulAut (ComponentL q)}

theorem extend (hA : ExtendsTwist p realWeilProjection.toMonoidHom (K.θ i) A)
    (hB : ExtendsTwist q realWeilProjection.toMonoidHom (K.θ j) B) (x : ComponentL p) :
    f.equiv (A x) = B (f.equiv x) := by
  have h : dualPointTwist p (K.θ i) x.left ≫ f.pin.groupIso.hom.hom.hom =
      dualPointTwist q (K.θ j) (x.left ≫ f.pin.groupIso.hom.hom.hom) :=
    sections_intertwine _ f.twist x.left
  rw [← inl_left_mul_inr_right x, map_mul A, hA.1, hA.2, map_mul f.equiv, f.onDual, f.onWeil,
    map_mul f.equiv, f.onDual, f.onWeil, map_mul B, hB.1, hB.2, h]

theorem shift_eq (a : WeilCocycles p realWeilProjection) (x : ComponentL p) :
    f.equiv (shift p realWeilProjection a x) =
      shift q realWeilProjection (K.compareCocycles i j p q a) (f.equiv x) := by
  have hr : (f.equiv x).right = x.right := congrArg SemidirectProduct.right (f.formula x)
  unfold shift
  rw [map_mul, f.onDual, hr]
  have hz : centralPoint p (a.val x.right) ≫ f.pin.groupIso.hom.hom.hom =
      centralPoint q ((K.compareCocycles i j p q a).val x.right) := f.compares.onTorus _
  rw [hz]

end KSpace.DualLift

set_option maxHeartbeats 650000 in
theorem kDual_spec : KDualStatement := by
  intro K i j p q
  refine ⟨KSpace.DualLift.exists_lift K i j p q, KSpace.DualLift.unique, fun f =>
    ⟨fun _ _ g h => f.comp g h, f.twist, ?_⟩⟩
  intro A B hA hB
  refine ⟨f.extend hA hB, fun a => ⟨K.compareCocycles i j p q a, fun _ _ => rfl,
    f.shift_eq a, ?_⟩⟩
  intro s x
  refine (f.equiv.injective.eq_iff).symm.trans ?_
  rw [f.shift_eq]
  unfold dualAd
  rw [map_mul, map_mul, map_inv, f.onDual, f.extend hA hB]

end Langlands.Endoscopy.MW
