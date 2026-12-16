import Langlands.GroupScheme.Lie.RelativeVectorGlobal
import Langlands.GroupScheme.Lie.RelativeVectorGluingProof
import Langlands.GroupScheme.Lie.RelativeVectorAffineProof
import Langlands.GroupScheme.Lie.RelativeVectorBaseChangeProof

/-! # The relative Lie scheme and its canonical affine charts -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.GroupScheme.Lie

private theorem pullAffine {S : Scheme.{u}} {R : CommRingCat.{u}}
    (G : GroupScheme S) [IsAffineHom G.X.hom] (b : Spec R ⟶ S) :
    IsAffineHom ((GroupScheme.baseChange b).obj G).X.hom := by
  change IsAffineHom (pullback.snd G.X.hom b)
  infer_instance

/-- An affine group scheme admits a relative Lie scheme with canonical equivariant
charts over every affine test of the base. -/
theorem relativeVector : RelativeVectorStatement.{u} := by
  obtain ⟨thickening, affine⟩ := relativeVectorAffine.{u}
  intro S G hG
  constructor
  · apply relativeVectorGluing G S.affineCover
    intro i
    exact (@affine _ ((GroupScheme.baseChange (S.affineCover.f i)).obj G)
      (pullAffine G (S.affineCover.f i))).1
  intro V R b H
  have : IsAffineHom H.X.hom := pullAffine G b
  have compose (W : RelativeVector H) (c : vectorScheme H ≅ W.X)
      (d : W.X ≅ (Over.pullback b).obj V.X) (hc : IsRelativeVectorChart W c)
      (hd : IsRelativeVectorBaseChange b V W d) : IsRelativeVectorPullChart V b (c ≪≫ d) := by
    intro A _ _ x
    rw [Iso.trans_hom, ← Category.assoc, hd]
    erw [← Category.assoc, hc]
    rfl
  obtain ⟨⟨W⟩, compare⟩ := relativeVectorBaseChange.2.1 b V
  obtain ⟨c, hc, _, act_c⟩ := (affine H).2 W
  obtain ⟨d, hd, _, act_d⟩ := compare W
  have he := compose W c d hc hd
  have unique (e : vectorScheme H ≅ (Over.pullback b).obj V.X)
      (h : IsRelativeVectorPullChart V b e) : e = c ≪≫ d := by
    -- The identity of the affine model is itself a point over its function algebra.
    obtain ⟨x, hx⟩ := (vectorPoints H (functionAlgebra H)).surjective (𝟙 (vectorScheme H))
    have eq := (h _ x).trans (he _ x).symm
    erw [hx, Category.id_comp, Category.id_comp] at eq
    have := thickening (functionAlgebra H)
    apply Iso.ext
    apply ((Over.mapPullbackAdj b).homEquiv (vectorScheme H) V.X).symm.injective
    apply (V.points _).injective
    apply Subtype.ext
    apply Over.OverMorphism.ext
    exact (cancel_epi (affineThickeningMap (functionAlgebra H))).mp eq
  refine ⟨c ≪≫ d, he, unique, ?_, fun W' c' d' hc' hd' => unique _ (compose W' c' d' hc' hd')⟩
  intro a ha T g x
  rw [Iso.trans_hom, ← Category.assoc, act_c a ha, act_d, Category.assoc]

end Langlands.GroupScheme.Lie
