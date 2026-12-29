import Langlands.Ngo.Hitchin.DiscBranch
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! # A deck transformation preserves a branch exactly when it fixes the centre -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.Ngo.Hitchin.Branch
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {k : Type u} [Field k] [IsAlgClosed k]
  {W S X Z : Scheme.{u}} (b : Z ⟶ Spec (.of k)) [LocallyOfFiniteType b]

include b in
private theorem fixed_point (g : Z ⟶ Z) (hg : g ≫ b = b)
    (y : Z) (hy : IsClosed {y}) (hf : g y = y) :
    Z.fromSpecResidueField y ≫ g = Z.fromSpecResidueField y := by
  apply (cancel_epi (Spec.map (residueFieldIsoBase b y hy).hom)).mp
  rw [← Category.assoc]
  change pointOfClosedPoint b y hy ≫ g = pointOfClosedPoint b y hy
  apply ext_of_apply_closedPoint_eq b
  · rw [Category.assoc, hg, pointOfClosedPoint_comp]
  · exact pointOfClosedPoint_comp _ _ _
  · rw [Scheme.Hom.comp_apply, pointOfClosedPoint_apply, hf]

include b in
theorem range_of_fix {p : Z ⟶ X} {d : S ⟶ X}
    (i j : W ⟶ pullback d p) [IsOpenImmersion i]
    (g : Z ⟶ Z) (hg : g ≫ b = b)
    (h₁ : j ≫ pullback.fst d p = i ≫ pullback.fst d p)
    (h₂ : j ≫ pullback.snd d p = i ≫ pullback.snd d p ≫ g)
    (z : W) (hz : ∀ w : W, w ⤳ z)
    (hy : IsClosed {(i ≫ pullback.snd d p) z})
    (hf : g ((i ≫ pullback.snd d p) z) = (i ≫ pullback.snd d p) z) :
    Set.range j ⊆ Set.range i := by
  have he : W.fromSpecResidueField z ≫ j = W.fromSpecResidueField z ≫ i := by
    apply pullback.hom_ext
    · rw [Category.assoc, h₁, Category.assoc]
    · rw [Category.assoc, h₂, Category.assoc, ← Category.assoc i, ← Category.assoc,
        ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField, Category.assoc,
        fixed_point b g hg _ hy hf]
  have hmem : j z ∈ Set.range i := by
    refine ⟨z, ?_⟩
    let w := IsLocalRing.closedPoint (W.residueField z)
    simpa only [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply] using
      congrArg (fun f : Spec (W.residueField z) ⟶ pullback d p => f w) he.symm
  rintro _ ⟨w, rfl⟩
  exact ((hz w).map j.continuous).mem_open i.isOpenMap.isOpen_range hmem

theorem fix_of_meet {P : Scheme.{u}} (i j : W ⟶ P) [IsClosedImmersion i]
    (q : P ⟶ Z) (g : Z ⟶ Z) [IsIso g] (h₂ : j ≫ q = i ≫ q ≫ g)
    (z : W) (hz : ∀ w : W, w ⤳ z) (hy : IsClosed {(i ≫ q) z})
    (w : W) (hw : j w ∈ Set.range i) :
    g ((i ≫ q) z) = (i ≫ q) z := by
  obtain ⟨t, ht⟩ := ((hz w).map j.continuous).mem_closed i.isClosedMap.isClosed_range hw
  have hc : IsClosed {g ((i ≫ q) z)} := by
    simpa only [Set.image_singleton] using g.isClosedMap _ hy
  symm
  apply ((hz t).map (i ≫ q).continuous).mem_closed hc
  change (i ≫ q) t = ((i ≫ q) ≫ g) z
  rw [Category.assoc, ← h₂, Scheme.Hom.comp_apply, ht, Scheme.Hom.comp_apply]

end Langlands.Ngo.Hitchin.Branch
