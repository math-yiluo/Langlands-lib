import Langlands.Geometry.Perverse.OrdinaryMixed
import Langlands.Geometry.Perverse.OrdinaryBoundsProof
import WeilConjectures.DeligneLaumon.Reduction.Weights

/-! # Degreewise control of arithmetic weights -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ProEtale.CondensedRing Langlands.Henniart.Laumon
open scoped CategoryTheory.Obj CategoryTheory.Functor
open DerivedCategory.TStructure

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

private lemma transferSubOrQuot {A B C : Type*} [Category* A] [Category* B] [Category* C]
    (G : A ⥤ C) [G.PreservesMonomorphisms] [G.PreservesEpimorphisms]
    (F : B ⥤ C) (ff : F.FullyFaithful)
    {K L : A} {K' L' : B} (a : F.obj K' ≅ G.obj K) (b : F.obj L' ≅ G.obj L)
    (h : (∃ f : L ⟶ K, Mono f) ∨ (∃ f : K ⟶ L, Epi f)) :
    (∃ f : L' ⟶ K', Mono f) ∨ (∃ f : K' ⟶ L', Epi f) := by
  have := ff.full
  have := ff.faithful
  rcases h with ⟨f, hf⟩ | ⟨f, hf⟩
  · refine Or.inl ⟨F.preimage (b.hom ≫ G.map f ≫ a.inv), F.mono_of_mono_map ?_⟩
    rw [Functor.map_preimage]
    infer_instance
  · refine Or.inr ⟨F.preimage (a.hom ≫ G.map f ≫ b.inv), F.epi_of_epi_map ?_⟩
    rw [Functor.map_preimage]
    infer_instance

section

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

local instance (priority := 31000) ordinaryCondensedDerived {Y : Scheme.{u}}
    (s : Y ⟶ Spec (.of k)) :
    HasDerivedCategory.{u + 1} (Endofunctor.IsoAlgebra
      (lowerStar (Profinite.padicAlgClRingObj ℓ) s.geometricGaloisFrobenius.asIso.inv)) :=
  HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1} _

local instance (priority := 31000) ordinaryWeilDerived : HasDerivedCategory.{u + 1}
    (ProEtaleWeilSheaf k ℓ X.left) :=
  HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1} _

/-- Cohomology of the native realization in the condensed Weil model. -/
def realizationOrdinaryIso (K : Db ℓ X.left) (i : ℤ) :
    (ProEtaleWeilSheaf.toCondensed k ℓ X.left).obj
        ((WeilComplex.homologySheaf i).obj ((weilRealization k ℓ X).obj K)).obj ≅
      (geometricFiberWeilLowerStar (Profinite.padicAlgClRingObj ℓ) X.hom).obj
        ((ordinary ℓ X.left i).obj K) := by
  have : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
  have : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
  have : IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›
  let e := WeilComplex.finiteBaseNativeDescentComparison (k₀ := k) (l := ℓ) (X := X.left)
  let F := ProEtaleWeilSheaf.toCondensed k ℓ X.left
  let G := geometricFiberWeilLowerStar (Profinite.padicAlgClRingObj ℓ) X.hom
  exact (F.mapDerivedCategoryHomologyFunctorIso i).app ((weilRealization k ℓ X).obj K).obj ≪≫
    (DerivedCategory.homologyFunctor _ i).mapIso (e.app K) ≪≫
    (G.mapDerivedCategoryHomologyFunctorIso i).symm.app K.obj

theorem arithmeticWeightLE_of_ordinary {ι : PadicAlgCl ℓ →+* ℂ} {w : ℝ} {K L : Db ℓ X.left}
    (hK : ArithmeticWeightLE ι w X K) (h : ∀ i : ℤ,
        (∃ f : (ordinary ℓ X.left i).obj L ⟶ (ordinary ℓ X.left i).obj K, Mono f) ∨
        (∃ f : (ordinary ℓ X.left i).obj K ⟶ (ordinary ℓ X.left i).obj L, Epi f)) :
    ArithmeticWeightLE ι w X L := by
  intro i
  have : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
  let F := (WeilSheaf.objectProperty k ℓ X.left).ι ⋙
    (ProEtaleWeilSheaf.condensedEquivalence k ℓ X.left).functor
  let ff := (WeilSheaf.objectProperty k ℓ X.left).fullyFaithfulι.comp
    (ProEtaleWeilSheaf.condensedEquivalence k ℓ X.left).fullyFaithfulFunctor
  let G := geometricFiberWeilLowerStar (Profinite.padicAlgClRingObj ℓ) X.hom
  let H := WeilComplex.homologySheaf (k₀ := k) (l := ℓ) (X := X.left) i
  let R := weilRealization k ℓ X
  have hm := transferSubOrQuot G F ff (K' := H.obj (R.obj K)) (L' := H.obj (R.obj L))
    (K := (ordinary ℓ X.left i).obj K) (L := (ordinary ℓ X.left i).obj L)
    (realizationOrdinaryIso X K i) (realizationOrdinaryIso X L i) (h i)
  rcases hm with ⟨f, hf⟩ | ⟨f, hf⟩
  · exact @WeilSheaf.IsMixedOfWeightsAtMost.of_mono k _ _ ℓ _ _ X.left _ _ ι _ _ _ f hf (hK i)
  · exact @WeilSheaf.IsMixedOfWeightsAtMost.of_epi k _ _ ℓ _ _ X.left _ _ ι _ _ _ f hf (hK i)

end

open DerivedCategory in
theorem ordinaryMixed : OrdinaryMixedStatement.{u} := by
  intro k _ _ ℓ _ _ ι X _ _ _ w K hK
  refine ⟨fun L h ↦ arithmeticWeightLE_of_ordinary X hK h, fun n ↦ ?_⟩
  obtain ⟨a, b⟩ := ordinary_truncations ℓ K n
  refine ⟨a, b, arithmeticWeightLE_of_ordinary X hK ?_, arithmeticWeightLE_of_ordinary X hK ?_⟩
  · intro i
    by_cases hi : i ≤ n
    · have : ((t.triangleLEGT n).obj K.obj).obj₃.IsGE (n + 1) :=
        inferInstanceAs (t.IsGE ((t.truncGT n).obj K.obj) (n + 1))
      have := isIso_homologyMap_mor₁ _ (t.triangleLEGT_distinguished n K.obj) (i - 1) i
        (by omega) (isZero_of_isGE _ (n + 1) _ (by omega)) (isZero_of_isGE _ (n + 1) _ (by omega))
      let e := asIso ((homologyFunctor _ i).map ((t.triangleLEGT n).obj K.obj).mor₁)
      have he : Mono e.hom := inferInstance
      exact Or.inl ⟨e.hom, he⟩
    · have hz := isZero_of_isLE ((t.truncLE n).obj K.obj) n i (by omega)
      exact Or.inl ⟨0, ⟨fun _ _ _ ↦ hz.eq_of_tgt _ _⟩⟩
  · intro i
    by_cases hi : n ≤ i
    · have := isIso_homologyMap_mor₂ _ (t.triangleLTGE_distinguished n K.obj) i (i + 1)
        rfl (isZero_of_isLE _ (n - 1) _ (by omega)) (isZero_of_isLE _ (n - 1) _ (by omega))
      let e := asIso ((homologyFunctor _ i).map ((t.triangleLTGE n).obj K.obj).mor₂)
      have he : Epi e.hom := inferInstance
      exact Or.inr ⟨e.hom, he⟩
    · have hz := isZero_of_isGE ((t.truncGE n).obj K.obj) n i (by omega)
      exact Or.inl ⟨0, ⟨fun _ _ _ ↦ hz.eq_of_tgt _ _⟩⟩

end Langlands.Geometry.Perverse
