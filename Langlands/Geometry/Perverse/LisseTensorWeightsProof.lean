import Langlands.Geometry.Perverse.LisseTensorWeights
import WeilConjectures.WeilSheaf.StalkTensor
import WeilConjectures.WeilSheaf.TraceFunctionTensor
import WeilConjectures.WeilSheaf.Triangle

/-! # Translating upper weight bounds by a lisse sheaf -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

variable {k : Type u} [Field k] [Finite k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  {X : Scheme.{u}} [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
  {ι : PadicAlgCl ℓ →+* ℂ} {v w : ℝ} {L : WeilSheaf k ℓ X}

/-- Tensor with `L` on constructible sheaves, expressed as internal Hom from its dual. -/
def tensorSheaf (L : WeilSheaf k ℓ X) (hL : L.IsLisse) : WeilSheaf k ℓ X ⥤ WeilSheaf k ℓ X :=
  (WeilSheaf.objectProperty k ℓ X).lift ((WeilSheaf.objectProperty k ℓ X).ι ⋙
    ProEtaleWeilSheaf.ihomFunctor k ℓ X (L.dual hL).obj) fun F ↦ (L.tensorObj F hL).property

lemma mixed_tensorSheaf (hL : L.IsLisse) (hp : L.IsPunctuallyPureOfWeight ι v)
    {F : WeilSheaf k ℓ X} (hF : F.IsMixedOfWeightsAtMost ι w) :
    (L.tensorObj F hL).IsMixedOfWeightsAtMost ι (w + v) := by
  let Φ := tensorSheaf L hL
  let Ψ := ProEtaleWeilSheaf.ihomFunctor k ℓ X (L.dual hL).obj
  have : PreservesFiniteColimits Ψ :=
    ProEtaleWeilSheaf.preservesFiniteColimits_ihomFunctor _ hL.dual
  have : PreservesFiniteLimits Φ := WeilSheaf.preservesFiniteLimits_of_comp_ι Φ Ψ (Iso.refl _)
  have : PreservesFiniteColimits Φ := WeilSheaf.preservesFiniteColimits_of_comp_ι Φ Ψ (Iso.refl _)
  have : Φ.Additive := Functor.additive_of_preserves_binary_products Φ
  refine hF.map_add Φ v (fun a G hG ↦ ?_)
  rw [add_comm a v]
  exact WeilSheaf.IsPunctuallyPureOfWeight.tensorObj hL hp hG

lemma mixed_tensorLisse (hL : L.IsLisse) (hp : L.IsPunctuallyPureOfWeight ι v)
    {K : WeilComplex k ℓ X} (hK : K.IsMixedOfWeightsAtMost ι w) :
    ((WeilComplex.tensorLisse L hL).obj K).IsMixedOfWeightsAtMost ι (w + v) := by
  intro j
  rw [add_right_comm w v (j : ℝ)]
  exact (mixed_tensorSheaf hL hp (hK j)).of_iso
    (WeilComplex.homologySheafTensorLisseIso L hL K j).symm

theorem lisseTensorWeights : LisseTensorWeightsStatement.{u} := by
  intro k _ _ ℓ _ _ X _ _ ι v L hL hp
  have hD : (L.dual hL).IsPunctuallyPureOfWeight ι (-v) := by
    intro x
    obtain ⟨e⟩ := WeilSheaf.nonempty_equiv_stalk_dual hL x
    exact FrobeniusModule.IsPureOfWeight.of_equiv e (hp x).dual
  refine ⟨hD, fun w K hK ↦ ⟨mixed_tensorLisse hL hp hK,
    (WeilComplex.tensorLisse (L.dual hL) hL.dual).obj K, ?_,
    WeilComplex.nonempty_tensorLisse_dual_iso_derivedHom L hL K⟩⟩
  rw [sub_eq_add_neg]
  exact mixed_tensorLisse hL.dual hD hK

end Langlands.Geometry.Perverse
