import Langlands.Geometry.Perverse.SimpleLissePure
import Langlands.Geometry.Perverse.SimpleLisseRealizationProof
import Langlands.Geometry.Perverse.GenericLissePurityProof
import Langlands.Geometry.Perverse.SmoothPurityProof
import Langlands.Geometry.Perverse.LisseBoundaryProof
import Langlands.Geometry.Perverse.OpenIntermediateProof
import Langlands.Geometry.Perverse.GenericLissityProof
import Langlands.Correspondence.Laumon.WeilRealizationOperations
import WeilConjectures.WeilSheaf.VerdierDualFinite

/-! # Passing from punctual purity to purity on a dense affine open -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Langlands.Henniart.Laumon
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    {ι : PadicAlgCl ℓ →+* ℂ} {w : ℝ}

private lemma pureOfSingleDegree {Z : Scheme.{u}} [Z.Over (Spec (.of k))]
    [LocallyOfFiniteType (Z ↘ Spec (.of k))] [QuasiCompact (Z ↘ Spec (.of k))]
    [IsSeparated (Z ↘ Spec (.of k))] (d : ℕ) [SmoothOfRelativeDimension d (Z ↘ Spec (.of k))]
    (R : WeilComplex k ℓ Z) (b : ℤ)
    (hz : ∀ i : ℤ, i ≠ b → IsZero ((WeilComplex.homologySheaf i).obj R))
    (hl : ((WeilComplex.homologySheaf b).obj R).IsLisse)
    (hp : ∃ v ≤ w + b, ((WeilComplex.homologySheaf b).obj R).IsPunctuallyPureOfWeight ι v) :
    ∃ v ≤ w, WeilPure ι v R := by
  let : HasDerivedCategory.{u + 1} (ProEtaleWeilSheaf k ℓ Z) :=
    HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1} _
  have : (WeilComplex.tStructure k ℓ Z).IsGE R b :=
    (WeilComplex.tStructure_isGE_iff R b).mpr ((DerivedCategory.isGE_iff R.obj b).mpr
      fun i hi ↦ (WeilComplex.isZero_homologySheaf_obj_iff i R).mp (hz i hi.ne))
  have : (WeilComplex.tStructure k ℓ Z).IsLE R b :=
    (WeilComplex.tStructure_isLE_iff R b).mpr ((DerivedCategory.isLE_iff R.obj b).mpr
      fun i hi ↦ (WeilComplex.isZero_homologySheaf_obj_iff i R).mp (hz i hi.ne'))
  obtain ⟨e⟩ := WeilComplex.nonempty_iso_shift_toComplex_homologySheaf R b
  obtain ⟨v, hv, h⟩ := hp
  refine ⟨v + ((-b : ℤ) : ℝ), by push_cast; linarith, ?_⟩
  exact ((weilPure_shift_iff _ (-b)).mpr (weilPure_of_lisse d hl h)).of_iso e.symm

variable {X Y : Over (Spec (.of k))}
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]

-- Pass the restriction functor and cohomology sheaf separately so that
-- identifying them does not require reducing the construction of pullback.
private lemma pureOnRestriction (j : Y ⟶ X) [IsAffine Y.left] [IrreducibleSpace Y.left]
    (d : ℕ) [SmoothOfRelativeDimension d Y.hom] (K : Heart ℓ X.left)
    (h : PreservesHeart ℓ j.left) [Simple ((restrictHeart ℓ j.left h).obj K)]
    (hl : LisseCohomology ℓ ((pull ℓ j.left).obj K.obj))
    (P : WeilSheaf k ℓ X.left ⥤ WeilSheaf k ℓ Y.left) (hP : P = WeilSheaf.upperStar j.left)
    (F : WeilSheaf k ℓ X.left)
    (hF : F = (WeilComplex.homologySheaf (-(d : ℤ))).obj ((weilRealization k ℓ X).obj K.obj))
    (hp : ∀ L : WeilSheaf k ℓ Y.left, (P.obj F ≅ L) →
      L.IsIrreducibleLisse → ∃ v ≤ w + (-(d : ℤ) : ℤ), L.IsPunctuallyPureOfWeight ι v) :
    ∃ v ≤ w, ArithmeticPure ι v Y ((pull ℓ j.left).obj K.obj) := by
  subst P F
  have : LocallyOfFiniteType (Y.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType Y.hom›
  have : QuasiCompact (Y.left ↘ Spec (.of k)) := ‹QuasiCompact Y.hom›
  have : IsSeparated (Y.left ↘ Spec (.of k)) := ‹IsSeparated Y.hom›
  have : SmoothOfRelativeDimension d (Y.left ↘ Spec (.of k)) :=
    ‹SmoothOfRelativeDimension d Y.hom›
  obtain ⟨hi, hz⟩ := (simpleLisseRealization ℓ).2 k Y d ((restrictHeart ℓ j.left h).obj K) hl
  refine pureOfSingleDegree d ((weilRealization k ℓ Y).obj ((pull ℓ j.left).obj K.obj))
    (-(d : ℤ)) hz hi.1 (hp _ ?_ hi)
  exact (WeilComplex.homologySheafUpperStarIso j.left _ _).symm ≪≫
    (WeilComplex.homologySheaf _).mapIso ((weilRealizationUpperStarIso ℓ j).app K.obj).symm

omit [IsSeparated X.hom] in
private lemma restrictIsSimple [IsAffine X.left] [IrreducibleSpace X.left]
    (d : ℕ) [SmoothOfRelativeDimension d X.hom] (K : Heart ℓ X.left) [Simple K]
    (hl : LisseCohomology ℓ K.obj) (V : X.left.Opens) [Nonempty V] [QuasiCompact V.ι] :
    ∃ h : PreservesHeart ℓ V.ι, Simple ((restrictHeart ℓ V.ι h).obj K) := by
  obtain ⟨h, _, hI⟩ := openIntermediate k (.inl inferInstance) ℓ Fact.out X.left V.toScheme X.hom V.ι
  have hb := lisseBoundary k (.inl inferInstance) ℓ Fact.out X.left X.hom d K hl V.toScheme V.ι h
  refine ⟨h, ((hI.1.2.2.2.2.2.2 K).mp ⟨inferInstance, fun hz ↦ ?_⟩).2⟩
  exact Simple.not_isZero K ((IsZero.iff_id_eq_zero K).mpr ((hb K hz).1 (𝟙 K)))

/-- A dense affine restriction is simple and pure of weight at most the original bound. -/
theorem simpleLissePure : SimpleLissePureStatement.{u} := by
  intro k _ _ ℓ _ _ ι X _ _ _ _ _ _ d _ K _ w hl hw
  have : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
  have : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
  have := isNoetherian_of_locallyOfFiniteType (X.left ↘ Spec (.of k))
  obtain ⟨U, hu, hp⟩ := genericLissePurity k ℓ ι X.left _ _
    ((WeilComplex.isMixedOfWeightsAtMost_iff.mp hw) (-(d : ℤ)))
  obtain ⟨V, hvu, hv, ha, hl'⟩ := exists_affine_lisse ℓ K.obj U hu.nonempty
  have : Nonempty V := Set.nonempty_coe_sort.mpr hv
  have : QuasiCompact V.ι := ⟨fun _ _ _ ↦ TopologicalSpace.NoetherianSpace.isCompact _⟩
  obtain ⟨h, hs⟩ := restrictIsSimple d K hl V
  let Y := Over.mk (V.ι ≫ X.hom)
  let j : Y ⟶ X := Over.homMk V.ι
  have : LocallyOfFiniteType Y.hom := inferInstanceAs (LocallyOfFiniteType (V.ι ≫ X.hom))
  have : QuasiCompact Y.hom := inferInstanceAs (QuasiCompact (V.ι ≫ X.hom))
  have : IsSeparated Y.hom := inferInstanceAs (IsSeparated (V.ι ≫ X.hom))
  have : SmoothOfRelativeDimension d Y.hom := by
    change SmoothOfRelativeDimension d (V.ι ≫ X.hom)
    rw [← Nat.zero_add d]
    infer_instance
  have : IsAffine Y.left := ha
  have : IrreducibleSpace Y.left := isIrreducible_iff_irreducibleSpace.mp
    ((IrreducibleSpace.isIrreducible_univ X.left).2.subset_irreducible
      hv V.isOpen subset_rfl (Set.subset_univ _))
  have : Simple ((restrictHeart ℓ j.left h).obj K) := hs
  have hd : DenseRange V.ι.base := by
    change Dense (Set.range V.ι)
    rw [V.range_ι]
    exact V.isOpen.dense hv
  refine ⟨Y, inferInstance, inferInstance, inferInstance, j,
    inferInstanceAs (IsOpenImmersion V.ι), inferInstanceAs (QuasiCompact V.ι),
    h, hd, ha, hs, ?_⟩
  refine pureOnRestriction j d K h hl' _ ?_ _ ?_ (hp V hvu)
  · rfl
  · rfl

end Langlands.Geometry.Perverse
