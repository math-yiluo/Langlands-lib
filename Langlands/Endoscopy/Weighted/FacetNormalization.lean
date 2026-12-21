import Langlands.Endoscopy.Weighted.FacetRestriction
import Langlands.GroupScheme.Rational.SplitRankTransport
import Langlands.GroupScheme.Rational.RootKernelIdentityWeights

/-! # Inherited normalization of split Lie charts -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {W R S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {M : Chart W P} {C : Chart R P} {E : Chart S P}

theorem insertRoots_refl {L : Type*} [Zero L] (z : R → L) :
    insertRoots (Set.Subset.refl R) z = z := by
  funext a
  simp [insertRoots, a.property]

theorem insertRoots_trans {L : Type*} [Zero L] (h : R ⊆ W) (l : S ⊆ R) (z : S → L) :
    insertRoots h (insertRoots l z) = insertRoots (l.trans h) z := by
  funext a
  by_cases ha : a.val ∈ R
  · simp [insertRoots, ha]
  · have hs : a.val ∉ S := fun e => ha (l e)
    simp [insertRoots, ha, hs]

namespace Chart

/-- Inherit a specified system of word vectors from an ambient chart. -/
def NormalizedBy (C : Chart R P) (w : Words W) : Prop :=
  ∃ (M : Chart W P) (h : R ⊆ W) (j : C.G ⟶ M.G), M.FromWords w ∧ M.Restricts C h j

theorem Restricts.refl (C : Chart R P) : C.Restricts C (Set.Subset.refl R) (𝟙 C.G) := by
  constructor
  · change IsClosedImmersion (𝟙 C.G.X.left)
    infer_instance
  · intro a
    exact ⟨a, Category.comp_id _, fun _ => rfl⟩
  · intro X z
    rw [insertRoots_refl]
    apply Additive.toMul.injective
    apply Subtype.ext
    exact Category.comp_id _

theorem Restricts.trans {h : R ⊆ W} {l : S ⊆ R} {j : C.G ⟶ M.G} {i : E.G ⟶ C.G}
    (hj : M.Restricts C h j) (hi : C.Restricts E l i) :
    M.Restricts E (l.trans h) (i ≫ j) := by
  refine ⟨hi.closed.comp hj.closed, ?_, ?_⟩
  · intro a
    obtain ⟨b, hb, eb⟩ := hj.torus a
    obtain ⟨c, hc, ec⟩ := hi.torus b
    refine ⟨c, ?_, fun χ => (ec χ).trans (eb χ)⟩
    change E.point c ≫ i.hom.hom ≫ j.hom.hom = M.point a
    rw [← Category.assoc, hc, hb]
  · intro X z
    rw [Lie.targetMapLinear_comp, LinearMap.comp_apply, hi.expand, hj.expand, insertRoots_trans]

theorem FromWords.normalizedBy {w : Words R} (hw : C.FromWords w) : C.NormalizedBy w :=
  ⟨C, Set.Subset.refl R, 𝟙 C.G, hw, Restricts.refl C⟩

theorem NormalizedBy.restrict {w : Words W} (hw : C.NormalizedBy w)
    {l : S ⊆ R} {i : E.G ⟶ C.G} (hi : C.Restricts E l i) : E.NormalizedBy w := by
  obtain ⟨M, h, j, hm, hj⟩ := hw
  exact ⟨M, l.trans h, i ≫ j, hm, hj.trans hi⟩

end Chart
end Langlands.Endoscopy.Weighted.Facet
