import Langlands.AlgebraicGeometry.ClosedFactorizationLocusProof
import Langlands.AlgebraicGeometry.ClosedLocusFromAffineChartsProof
import Langlands.AlgebraicGeometry.FlatEquivalenceRelation.Classifier
import Langlands.AlgebraicGeometry.HilbertSchemeUniversalFamily.Globalization
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation

/-! # Inclusion in a closed subscheme along a finite flat family -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry

universe u

namespace Langlands.AlgebraicGeometry.NormalizationModuli

open Scheme.IdealSheafData FlatEquivalenceRelation AffineClosedFactorizationLocus

variable {S X Y T U : Scheme.{u}}

/-- The full changed source lies in the closed subscheme of `I`, including
its scheme structure. -/
def VanishesAfter (f : X ⟶ S) (I : X.IdealSheafData) (t : T ⟶ S) : Prop :=
  I.comap (pullback.fst f t) = ⊥

lemma vanishesAfter_iff {f : X ⟶ S} {I : X.IdealSheafData} {t : T ⟶ S}
    {a : Y ⟶ X} {p : Y ⟶ T} (sq : IsPullback a p f t) :
    VanishesAfter f I t ↔ I.comap a = ⊥ := by
  rw [VanishesAfter, comap_eq_bot_iff, comap_eq_bot_iff,
    ← sq.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso]

lemma vanishesAfter_comp (f : X ⟶ S) (I : X.IdealSheafData) (t : T ⟶ S) (b : U ⟶ T) :
    VanishesAfter f I (b ≫ t) ↔
      (I.comap (pullback.fst f t)).comap (pullback.fst (pullback.snd f t) b) = ⊥ := by
  rw [← comap_comp]
  exact vanishesAfter_iff ((IsPullback.of_hasPullback (pullback.snd f t) b).paste_horiz
    (IsPullback.of_hasPullback f t))

private lemma vanishes_local (f : X ⟶ S) (I : X.IdealSheafData) (t : T ⟶ S)
    (h : ∀ V : S.affineOpens, VanishesAfter f I ((t ⁻¹ᵁ V.1).ι ≫ t)) :
    VanishesAfter f I t := by
  let 𝒰 : T.OpenCover := T.openCoverOfIsOpenCover (fun V : S.affineOpens => t ⁻¹ᵁ V.1)
    (t.iSup_preimage_eq_top (iSup_affineOpens_eq_top S))
  let 𝒱 : (pullback f t).OpenCover := 𝒰.pullback₁ (pullback.snd f t)
  apply HilbertSchemeUniversalFamily.eq_of_comap_eq 𝒱.f 𝒱.iSup_opensRange
  intro V
  rw [comap_bot]
  exact (vanishesAfter_comp f I t _).mp (h V)

private lemma affine_vanishing_locus {R : CommRingCat.{u}} [IsNoetherianRing R]
    (X : Over (Spec R)) [IsFinite X.hom] [Flat X.hom] (I : X.left.IdealSheafData) :
    ∃ (Z : Scheme.{u}) (j : Z ⟶ Spec R), IsClosedImmersion j ∧
      ∀ ⦃T : Scheme.{u}⦄ (t : T ⟶ Spec R),
        (∃ k : T ⟶ Z, k ≫ j = t) ↔ VanishesAfter X.hom I t := by
  have : IsAffine X.left := isAffine_of_isAffineHom X.hom
  let φ : R ⟶ Γ(X.left, ⊤) := (Scheme.ΓSpecIso R).inv ≫ X.hom.appTop
  have hfin : φ.hom.Finite := X.hom.finite_appTop.comp
    (RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv).2)
  have hflat : φ.hom.Flat := (RingHom.Flat.of_bijective (f := (Scheme.ΓSpecIso R).inv.hom)
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv)).comp X.hom.flat_appTop
  have : Module.Finite R ((algΓ R).obj X).unop := hfin
  have : Module.Flat R ((algΓ R).obj X).unop := hflat
  have : Module.FinitePresentation R ((algΓ R).obj X).unop := Module.finitePresentation_of_finite R _
  have : Module.Projective R ((algΓ R).obj X).unop := Module.Flat.projective_of_finitePresentation
  have hc : HasFpqcProjectiveCoordinateModule X :=
    ⟨CommAlgCat.of R R, inferInstance,
      Module.Projective.of_equiv' (TensorProduct.lid R ((algΓ R).obj X).unop).symm⟩
  let A : Over (Spec R) := Over.mk (𝟙 _)
  let L := I.comap (fst X A).left
  let D := Over.mk (L.subschemeι ≫ (X ⊗ A).hom)
  let d : D ⟶ X ⊗ A := Over.homMk L.subschemeι rfl
  obtain ⟨Z, j, hj, hZ⟩ := ClosedFactorizationLocusProof.closedFactorizationLocus
    R X inferInstance inferInstance hc A D d (show IsClosedImmersion L.subschemeι by infer_instance)
  refine ⟨Z.left, j.left, hj, fun {T} t => ?_⟩
  let t' : Over.mk t ⟶ A := Over.mkIdTerminal.from _
  have ht : t'.left = t := by simpa [A] using t'.w
  have hf := (over_factorization_iff j t').symm
  rw [ht] at hf
  refine hf.trans ((hZ _ t').trans ((over_factorization_iff d _).trans ?_))
  change (∃ k, k ≫ L.subschemeι = (X ◁ t').left) ↔ _
  rw [← ker_le_ker_iff_exists, ker_subschemeι, show L = I.comap (fst X A).left from rfl, comap_le_ker_iff,
    VanishesAfter, comap_eq_bot_iff]
  have he : (X ◁ t').left ≫ (fst X A).left = pullback.fst X.hom t :=
    congrArg CommaMorphism.left (whiskerLeft_fst X t')
  rw [he]

/-- Scheme-theoretic vanishing along an entire finite flat family over a
locally Noetherian base is represented by a closed subscheme of the base. -/
theorem closed_vanishing_locus [IsLocallyNoetherian S] (f : X ⟶ S) [IsFinite f] [Flat f]
    (I : X.IdealSheafData) :
    ∃ (Z : Scheme.{u}) (j : Z ⟶ S), IsClosedImmersion j ∧
      ∀ ⦃T : Scheme.{u}⦄ (t : T ⟶ S),
        (∃ k : T ⟶ Z, k ≫ j = t) ↔ VanishesAfter f I t := by
  refine closedLocusFromAffineCharts S (fun {_} t => VanishesAfter f I t)
    (fun {_ _} b t ht => ?_) (fun {_} t => vanishes_local f I t) fun U => ?_
  · rw [vanishesAfter_comp, show I.comap (pullback.fst f t) = ⊥ from ht, comap_bot]
  let r := U.2.fromSpec
  have : IsNoetherianRing Γ(S, U.1) := IsLocallyNoetherian.component_noetherian U
  have : IsFinite (Over.mk (pullback.snd f r)).hom := inferInstanceAs (IsFinite (pullback.snd f r))
  have : Flat (Over.mk (pullback.snd f r)).hom := inferInstanceAs (Flat (pullback.snd f r))
  obtain ⟨Z, j, hj, hZ⟩ := affine_vanishing_locus (Over.mk (pullback.snd f r))
    (I.comap (pullback.fst f r))
  refine ⟨Z, j ≫ U.2.isoSpec.inv, inferInstance, fun {T} t => ?_⟩
  have ht : (t ≫ U.2.isoSpec.hom) ≫ r = t ≫ U.1.ι := by
    simp [r, U.2.isoSpec_hom_fromSpec]
  have hf := factorization_comp_iso_iff j (t ≫ U.2.isoSpec.hom) U.2.isoSpec.symm
  simp only [Iso.symm_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id] at hf
  rw [hf, hZ, ← ht, vanishesAfter_comp f I r]
  rfl

lemma vanishesAfter_subscheme {f : X ⟶ S} {t : T ⟶ S} {a : Y ⟶ X} {p : Y ⟶ T}
    (sq : IsPullback a p f t) (I J : X.IdealSheafData) :
    VanishesAfter (J.subschemeι ≫ f) (I.comap J.subschemeι) t ↔ I.comap a ≤ J.comap a := by
  have h := (HilbertSchemeUniversalFamily.isPullback_comap a J).flip
  rw [vanishesAfter_iff (h.paste_vert sq), ← comap_comp, h.w, comap_comp,
    comap_eq_bot_iff, ker_subschemeι]

/-- A closed subscheme finite flat over the base is contained in another
closed subscheme after parameter change exactly on a closed locus. -/
theorem closed_inclusion_locus [IsLocallyNoetherian S] (f : X ⟶ S) (I J : X.IdealSheafData)
    [IsFinite (J.subschemeι ≫ f)] [Flat (J.subschemeι ≫ f)] :
    ∃ (Z : Scheme.{u}) (j : Z ⟶ S), IsClosedImmersion j ∧
      ∀ ⦃T Y : Scheme.{u}⦄ {a : Y ⟶ X} {p : Y ⟶ T} {t : T ⟶ S}, IsPullback a p f t →
        ((∃ k : T ⟶ Z, k ≫ j = t) ↔ I.comap a ≤ J.comap a) := by
  obtain ⟨Z, j, hj, h⟩ := closed_vanishing_locus (J.subschemeι ≫ f) (I.comap J.subschemeι)
  exact ⟨Z, j, hj, fun {_ _ _ _ t} sq => (h t).trans (vanishesAfter_subscheme sq I J)⟩

end Langlands.AlgebraicGeometry.NormalizationModuli
