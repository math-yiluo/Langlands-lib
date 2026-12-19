import Langlands.Geometry.Perverse.WeilVanishing
import Langlands.Geometry.Perverse.WeilPointSectionsProof
import Langlands.Geometry.Perverse.TensorWeightsProof
import Langlands.Geometry.Perverse.WeilWeightsProof
import WeilConjectures.WeilSheaf.OpenClosedTriangle
import WeilConjectures.WeilSheaf.UpperStarConstant

/-! # Geometric vanishing via adjunction and the forgetful tensor comparison -/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Opposite AlgebraicGeometry
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

section

variable {C D E G : Type*} [Category C] [Category D] [Category E] [Category G]
  [HasZeroMorphisms E] [HasZeroMorphisms G]

private lemma vanish_by_adjunction {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    {U : C ⥤ E} {V : D ⥤ G} {P : E ⥤ G} [P.PreservesZeroMorphisms]
    (e : L ⋙ V ≅ U ⋙ P) {A : C} {B N : D} (s : L.obj A ≅ B)
    (h : ∀ g : A ⟶ R.obj N, U.map g = 0) (f : B ⟶ N) : V.map f = 0 := by
  let g := adj.homEquiv A N (s.hom ≫ f)
  have hg : V.map (L.map g) = 0 := by
    apply (cancel_mono (e.hom.app (R.obj N))).mp
    rw [← Functor.comp_map, e.hom.naturality, Functor.comp_map, h, Functor.map_zero,
      comp_zero, zero_comp]
  have he : L.map g ≫ adj.counit.app N = s.hom ≫ f :=
    (adj.homEquiv A N).symm_apply_apply _
  apply (cancel_epi (V.map s.hom)).mp
  rw [← V.map_comp, ← he, V.map_comp, hg, zero_comp, comp_zero]

private def tensorRightComparison [MonoidalCategory C] [MonoidalCategory D] (F : C ⥤ D)
    (e : tensor C ⋙ F ≅ F.prod F ⋙ tensor D) (K : C) :
    tensorRight K ⋙ F ≅ F ⋙ tensorRight (F.obj K) :=
  NatIso.ofComponents (fun A ↦ e.app (A, K)) (fun {A B} f ↦ by
    have h := e.hom.naturality (Prod.mkHom f (𝟙 K))
    change F.map (f ⊗ₘ 𝟙 K) ≫ e.hom.app (B, K) =
      e.hom.app (A, K) ≫ (F.map f ⊗ₘ F.map (𝟙 K)) at h
    erw [F.map_id K, tensorHom_id f K, tensorHom_id (F.map f) (F.obj K)] at h
    exact h)

end

attribute [local instance 1100] CategoryTheory.instOverClass

variable {k : Type u} [Field k] [Finite k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  {X : Scheme.{u}} [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
  [QuasiCompact (X ↘ Spec (.of k))]

lemma vanish_from_constant [QuasiSeparated (X ↘ Spec (.of k))] (N : WeilComplex k ℓ X)
    (h : ∀ x, (N.cohomology 0).frobenius x = x → x = 0)
    (f : WeilComplex.singleComplex 0 (WeilSheaf.adicConstant k ℓ X) ⟶ N) :
    WeilComplex.forget.map f = 0 := by
  let a := X ↘ Spec (.of k)
  let A := WeilComplex.singleComplex 0 (WeilSheaf.adicConstant k ℓ (Spec (.of k)))
  let s : (WeilComplex.upperStar a).obj A ≅
      WeilComplex.singleComplex 0 (WeilSheaf.adicConstant k ℓ X) :=
    (WeilSheaf.toComplexCompUpperStarIso a).app _ ≪≫
      WeilSheaf.toComplex.mapIso (WeilSheaf.upperStarAdicConstantIso a)
  refine vanish_by_adjunction (WeilComplex.upperStarDerivedLowerStarAdjunction a)
    (WeilComplex.upperStarCompForgetIso a) s ?_ f
  obtain ⟨e, hz, he⟩ := weilPointSections k ℓ ((WeilComplex.derivedLowerStar a).obj N) 0
  intro g
  exact e.injective ((h _ (he g).2).trans hz.symm)

open ProEtaleWeilSheaf

variable [IsSeparated (X ↘ Spec (.of k))]

local instance (priority := 20000) : HasDerivedCategory.{u + 1} (ProEtaleWeilSheaf k ℓ X) :=
  HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1} _

set_option maxHeartbeats 600000 in
lemma vanish_from_weilHom (K M : WeilComplex k ℓ X)
    (h : ∀ x, ((weilHom K M).cohomology 0).frobenius x = x → x = 0)
    (f : K ⟶ M) : WeilComplex.forget.map f = 0 := by
  let C := nativeDerivedClosedComparison k ℓ X
  let := C.weilClosed.monoidal
  let := C.ordinaryClosed.monoidal
  let U := nativeForget k ℓ X
  let A := WeilComplex.singleComplex 0 (WeilSheaf.adicConstant k ℓ X)
  let s : (tensorRight K.obj).obj A.obj ≅ K.obj :=
    (tensorRight K.obj).mapIso C.weilUnit.symm ≪≫ λ_ K.obj
  have : (tensorRight (U.obj K.obj)).IsLeftAdjoint :=
    (C.ordinaryClosed.adjunction (U.obj K.obj)).isLeftAdjoint
  refine vanish_by_adjunction (C.weilClosed.adjunction K.obj)
    (tensorRightComparison U C.tensorComparison K.obj) s ?_ f.hom
  intro g
  let e := (C.homModels.nativeModel M.obj).app (op K.obj)
  let m : A ⟶ weilHom K M := ObjectProperty.homMk (g ≫ e.hom)
  have hm : U.map (g ≫ e.hom) = 0 := vanish_from_constant (weilHom K M) h m
  apply (cancel_mono (U.map e.hom)).mp
  exact (U.map_comp g e.hom).symm.trans (hm.trans zero_comp.symm)

lemma weilWeightGE_shift {ι : PadicAlgCl ℓ →+* ℂ} {w : ℝ} {M : WeilComplex k ℓ X}
    (hM : WeilWeightGE ι w M) (i : ℤ) : WeilWeightGE ι (w + i) (M⟦i⟧) := by
  obtain ⟨e⟩ := weilDual_shift M i
  unfold WeilWeightGE at *
  rw [show -(w + (i : ℝ)) = -w + ((-i : ℤ) : ℝ) by push_cast; ring]
  exact (hM.shift (-i)).of_iso e.symm

theorem weilVanishing : WeilVanishingStatement.{u} := by
  intro k _ _ ℓ _ _ X _ _ _
  refine ⟨fun N ↦ vanish_from_constant N, fun K M ↦
    ⟨vanish_from_weilHom K M, fun ι v w i hK hM hgap ↦ ?_⟩⟩
  apply vanish_from_weilHom
  have h := (tensorWeights k ℓ X ι v (w + i) K (M⟦i⟧) hK).2 (weilWeightGE_shift hM i)
  exact (h.2 0).2 (by simpa using hgap)

end Langlands.Geometry.Perverse
