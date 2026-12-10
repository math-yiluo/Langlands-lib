import Langlands.Geometry.LambdaAdicWeilSheaf
import Langlands.Geometry.EtaleFrobeniusOperatorTransport

/-! # Independence of the geometric fibre for the λ-adic Frobenius operators -/

noncomputable section

namespace Langlands.Geometry.LambdaAdicWeilSheafFibreIndependence

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open EtaleDerivedSections EtaleDerivedGlobalPullback EtaleInverseImage
open EtaleFrobeniusCorrespondenceLefschetz EtaleSmoothProperPurity
open EtaleFrobeniusOperatorTransport LambdaAdicWeilSheaf

universe u wX wY wR

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

section Projection

variable {𝒪 : Type u} [CommRing 𝒪]

local notation "I[" f "]" => inverseImage f 𝒪

/-- For a morphism `p : X' ⟶ X` over `X₀` (`p ≫ pr = pr'`), the comparison of the two
inverse images `p^* (pr^* L)` and `pr'^* L` of a system `L` on `X₀`: the square comparison of
the composite inverse images followed by the identification of `(𝟙 X₀)^* L` with `L`. -/
def projectionComparisonIso {X₀ X X' : Scheme.{u}} {pr : X ⟶ X₀} {pr' : X' ⟶ X₀}
    {p : X' ⟶ X} (L : ℕᵒᵖ ⥤ ModuleSheaf X₀ 𝒪) (hp : p ≫ pr = pr') :
    (L ⋙ I[pr]) ⋙ I[p] ≅ L ⋙ I[pr'] :=
  projectionCoefficientSquareIso L (hp.trans (Category.comp_id pr').symm) ≪≫
    Functor.isoWhiskerRight
      (Functor.isoWhiskerLeft L (inverseImageId 𝒪 X₀) ≪≫ Functor.rightUnitor L) I[pr']

/-- The comparison `projectionComparisonIso` carries the pulled back Frobenius structure of
`pr^* L` to the Frobenius structure of `pr'^* L`, for lifts `F`, `F'` of the same power of the
Frobenius of `X₀` intertwined by `p`. -/
theorem projectionComparisonIso_frobenius {k : Type u} [Field k] [Finite k]
    {X₀ X X' : Scheme.{u}} (f₀ : X₀ ⟶ Spec (.of k)) {pr : X ⟶ X₀} {pr' : X' ⟶ X₀}
    {p : X' ⟶ X} {F : X ⟶ X} {F' : X' ⟶ X'} (j : ℕ) (hp : p ≫ pr = pr')
    (hf : F' ≫ p = p ≫ F)
    (hF : F ≫ pr = pr ≫ End.asHom (End.of f₀.modelFrobenius ^ j))
    (hF' : F' ≫ pr' = pr' ≫ End.asHom (End.of f₀.modelFrobenius ^ j))
    (L : ℕᵒᵖ ⥤ ModuleSheaf X₀ 𝒪) :
    Functor.whiskerRight (projectionComparisonIso L hp).hom I[F'] ≫
        ((Functor.associator L I[pr'] I[F']).hom ≫
          Functor.whiskerLeft L (frobeniusCoefficient (𝒪 := 𝒪) f₀ pr' F' j hF')) =
      frobeniusCoefficientPullback hf ((Functor.associator L I[pr] I[F]).hom ≫
        Functor.whiskerLeft L (frobeniusCoefficient (𝒪 := 𝒪) f₀ pr F j hF)) ≫
        (projectionComparisonIso L hp).hom := by
  have hp' : p ≫ pr = pr' ≫ 𝟙 X₀ := hp.trans (Category.comp_id pr').symm
  have h := frobeniusCoefficient_baseChange f₀ f₀ rfl rfl j hp' hf hF hF' L
  let ε : L ⋙ I[𝟙 X₀] ≅ L :=
    Functor.isoWhiskerLeft L (inverseImageId 𝒪 X₀) ≪≫ Functor.rightUnitor L
  have hε : (Functor.associator (L ⋙ I[𝟙 X₀]) I[pr'] I[F']).hom ≫
      Functor.whiskerLeft (L ⋙ I[𝟙 X₀]) (frobeniusCoefficient (𝒪 := 𝒪) f₀ pr' F' j hF') ≫
        Functor.whiskerRight ε.hom I[pr'] =
      Functor.whiskerRight (Functor.whiskerRight ε.hom I[pr']) I[F'] ≫
        (Functor.associator L I[pr'] I[F']).hom ≫
          Functor.whiskerLeft L (frobeniusCoefficient (𝒪 := 𝒪) f₀ pr' F' j hF') := by
    refine NatTrans.ext (funext fun n => ?_)
    simp only [NatTrans.comp_app, Functor.associator_hom_app, Functor.whiskerLeft_app,
      Functor.whiskerRight_app]
    erw [Category.id_comp, Category.id_comp]
    exact ((frobeniusCoefficient (𝒪 := 𝒪) f₀ pr' F' j hF').naturality (ε.hom.app n)).symm
  change Functor.whiskerRight ((projectionCoefficientSquareIso L hp').hom ≫
      Functor.whiskerRight ε.hom I[pr']) I[F'] ≫ _ =
    _ ≫ (projectionCoefficientSquareIso L hp').hom ≫ Functor.whiskerRight ε.hom I[pr']
  rw [Functor.whiskerRight_comp, Category.assoc, ← hε, reassoc_of% h]

end Projection

/-- Two algebraic closures of `k` have isomorphic spectra over `Spec k`. -/
theorem exists_specIso_algClosure (k Ω Ω' : Type u) [Field k] [Field Ω] [Algebra k Ω]
    [IsAlgClosure k Ω] [Field Ω'] [Algebra k Ω'] [IsAlgClosure k Ω'] :
    ∃ eΩ : Spec (.of Ω') ≅ Spec (.of Ω),
      eΩ.hom ≫ Spec.algebraMap k Ω = Spec.algebraMap k Ω' := by
  let σ : Ω ≃ₐ[k] Ω' := IsAlgClosure.equiv k Ω Ω'
  refine ⟨Scheme.Spec.mapIso σ.toRingEquiv.toCommRingCatIso.op, ?_⟩
  change Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap k Ω)) = Spec.map (CommRingCat.ofHom (algebraMap k Ω'))
  rw [← Spec.map_comp]
  congr 1
  ext x
  exact σ.commutes x

/-- **Independence of the geometric fibre** [Deligne, Weil II, §1.1.14]. The Frobenius
operators on the λ-adic cohomology of two geometric fibres of `X₀` are conjugate, and so are
the local operators at corresponding fixed points. -/
theorem geometricFibreIndependence : GeometricFibreIndependenceStatement.{u, wX, wY, wR} := by
  intro k _ _ Ω Ω' _ _ _ _ _ _ X₀ X X' f₀ pr s pr' s' hX hX' 𝒪 _ K _ _ _ _ _ L j _
    Fj hFj hFs Fj' hFj' hFs' S φ S' φ'
  -- an isomorphism of the two squares intertwines the Frobenius lifts
  have key : ∀ (eΩ : Spec (.of Ω') ≅ Spec (.of Ω)) (g : X' ≅ X), g.hom ≫ pr = pr' →
      g.hom ≫ s = s' ≫ eΩ.hom → Fj' ≫ g.hom = g.hom ≫ Fj := by
    intro eΩ g hg hgs
    refine hX.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, hg, hFj, reassoc_of% hg, hFj']
    · rw [Category.assoc, Category.assoc, hgs, hFs, hgs, reassoc_of% hFs']
  refine ⟨fun i => ?_, fun eΩ _ g hg hgs y' y hy => ?_⟩
  · obtain ⟨eΩ, heΩ⟩ := exists_specIso_algClosure k Ω Ω'
    have hX'' : IsPullback pr' (s' ≫ eΩ.hom) f₀ (Spec.algebraMap k Ω) :=
      hX'.of_iso (Iso.refl _) (Iso.refl _) eΩ (Iso.refl _) (by simp) (by simp) (by simp)
        (by rw [Iso.refl_hom, Category.comp_id, heΩ])
    let g := hX''.isoIsPullback _ _ hX
    have hg : g.hom ≫ pr = pr' := hX''.isoIsPullback_hom_fst _ _ hX
    have hgs : g.hom ≫ s = s' ≫ eΩ.hom := hX''.isoIsPullback_hom_snd _ _ hX
    exact exists_frobeniusOperator_conj K g (key eΩ g hg hgs) φ φ' (projectionComparisonIso L hg)
      (projectionComparisonIso_frobenius f₀ j hg (key eΩ g hg hgs) hFj hFj' L) i
  · exact exists_localOperator_conj K (key eΩ g hg hgs) φ φ' (projectionComparisonIso L hg)
      (projectionComparisonIso_frobenius f₀ j hg (key eΩ g hg hgs) hFj hFj' L) eΩ hy y.2.2
      y'.2.2

end Langlands.Geometry.LambdaAdicWeilSheafFibreIndependence
