import Langlands.GroupScheme.Absolute.CommonTorusFromNormalizerDoubleCoset
import Langlands.GroupScheme.Absolute.SplitBruhatRationalPointsProof
import Langlands.GroupScheme.Rational.GeometricBorelMinimalParabolic
import Langlands.GroupScheme.Rational.MinimalParabolicConjugacyProof

/-! # A common split maximal torus of geometric Borel subgroups -/

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

variable {k : Type u} [Field k]
  {G B B' : GroupScheme (Spec (CommRingCat.of k))}
  {T : CommGroupScheme (Spec (CommRingCat.of k))}

/-- Two field-defined geometric Borels share a conjugate of a split maximal
torus in the first Borel. The factorizations are maps of group schemes. -/
theorem exists_commonSplitMaximalTorus_of_geometricBorels
    (hG : IsConnectedReductive G) (b : B ⟶ G) (b' : B' ⟶ G)
    (hb : IsGeometricBorelSubgroup b) (hb' : IsGeometricBorelSubgroup b')
    (t : T.toGrp ⟶ G) (ht : IsMaximalTorus t) (hT : IsSplitTorus T.toGrp)
    (f : T.toGrp ⟶ B) (hf : f ≫ b = t) :
    ∃ (t' : T.toGrp ⟶ G) (f₁ : T.toGrp ⟶ B) (f₂ : T.toGrp ⟶ B'),
      IsMaximalTorus t' ∧ f₁ ≫ b = t' ∧ f₂ ≫ b' = t' := by
  obtain ⟨g, e, he⟩ := minimalParabolicConjugacy k G hG B B' b b'
    hb.isMinimalParabolicSubgroup hb'.isMinimalParabolicSubgroup
  obtain ⟨w, hw⟩ := splitBruhatRationalPoints k G B T b t hG ⟨hb.1, ht, f, hf⟩ hT
  obtain ⟨n, hn⟩ := QuotientGroup.mk_surjective (w.symm (DoubleCoset.mk _ _ g))
  let Bk := (SubgroupFunctor.range b).carrier (Over.mk (𝟙 (Spec (CommRingCat.of k))))
  have hd : DoubleCoset.mk Bk Bk n.val = DoubleCoset.mk Bk Bk g := by
    rw [← hw n, hn, Equiv.apply_symm_apply]
  obtain ⟨p, hp, q, hq, hg⟩ := DoubleCoset.eq.mp hd
  obtain ⟨b₁, rfl⟩ := SubgroupFunctor.mem_range.mp hp
  obtain ⟨b₂, rfl⟩ := SubgroupFunctor.mem_range.mp hq
  obtain ⟨t', f₁, f₂, h⟩ := commonTorusOfNormalizerDoubleCoset b b' t f ht hf g e he b₁ b₂ n hg
  exact ⟨t', f₁, f₂, h⟩

/-- Rational common-torus existence with actual split torus maps. -/
def TwoGeometricBorelCommonSplitTorusStatement : Prop :=
  ∀ (k : Type u) [Field k] (G B B' : GroupScheme (Spec (CommRingCat.of k)))
    (_hG : IsConnectedReductive G) (b : B ⟶ G) (b' : B' ⟶ G),
    IsGeometricBorelSubgroup b → IsGeometricBorelSubgroup b' →
    ∀ (T : CommGroupScheme (Spec (CommRingCat.of k))) (t : T.toGrp ⟶ G),
      IsMaximalTorus t → IsSplitTorus T.toGrp → ∀ (f : T.toGrp ⟶ B), f ≫ b = t →
      ∃ (t' : T.toGrp ⟶ G) (f₁ : T.toGrp ⟶ B) (f₂ : T.toGrp ⟶ B'),
        IsMaximalTorus t' ∧ f₁ ≫ b = t' ∧ f₂ ≫ b' = t'
theorem twoGeometricBorelCommonSplitTorus : TwoGeometricBorelCommonSplitTorusStatement.{u} := by
  intro k _ G B B' hG b b' hb hb' T t ht hT f hf
  exact exists_commonSplitMaximalTorus_of_geometricBorels hG b b' hb hb' t ht hT f hf

end Langlands.GroupScheme
