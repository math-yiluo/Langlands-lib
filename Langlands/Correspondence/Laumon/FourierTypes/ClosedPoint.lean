import Langlands.Correspondence.Laumon.FourierTypes
import WeilConjectures.WeilSheaf.Localization
import WeilConjectures.WeilSheaf.TateTwistPullback

/-!
# Closed point data and the punctual Fourier formulas
-/

noncomputable section

universe u

open CategoryTheory Limits Pretriangulated AlgebraicGeometry

namespace Langlands.Henniart.Laumon.FourierPointDatum

variable {k : Type u} [Field k] [Finite k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

/-- Construct the Fourier point datum from a finite closed subscheme and a Weil sheaf on it. -/
def ofClosedImmersion {Z : Scheme.{u}} [Z.Over (Spec (CommRingCat.of k))]
    [IsFinite (Z ↘ Spec (CommRingCat.of k))] (i : Z ⟶ affineLine k) [IsClosedImmersion i]
    [i.IsOver (Spec (CommRingCat.of k))] (E : WeilSheaf k ℓ Z) : FourierPointDatum k ℓ := by
  let X' := pullback i (affinePlane.fst k)
  let q : X' ⟶ Z := pullback.fst i (affinePlane.fst k)
  let i' : X' ⟶ affinePlane k := pullback.snd i (affinePlane.fst k)
  let π : X' ⟶ affineLine k := i' ≫ affinePlane.snd k
  let base := Spec (CommRingCat.of k)
  let : X'.Over base := ⟨i' ≫ affinePlane k ↘ base⟩
  have : i'.IsOver base := ⟨rfl⟩
  have : π.IsOver base := inferInstanceAs ((i' ≫ affinePlane.snd k).IsOver base)
  have : q.IsOver base := ⟨by
    change q ≫ Z ↘ base = i' ≫ affinePlane.fst k ≫ _
    rw [← comp_over i base, ← Category.assoc, pullback.condition, Category.assoc]⟩
  have hP : IsPullback q π (Z ↘ base) (affineLine k ↘ base) := by
    have h := (IsPullback.of_hasPullback i (affinePlane.fst k)).paste_vert
      (IsPullback.of_hasPullback (affineLine k ↘ base) (affineLine k ↘ base))
    rwa [comp_over] at h
  have : IsFinite π := MorphismProperty.of_isPullback hP inferInstance
  have : LocallyOfFiniteType (X' ↘ base) := inferInstanceAs (LocallyOfFiniteType (i' ≫ _))
  exact
    { Z := Z, X' := X', i := i, q := q, i' := i', π := π, comp_snd := rfl
      isPullback := IsPullback.of_hasPullback _ _, sheaf := E }

/-- The projection of a Fourier point datum is the base change of the structure map of `Z`. -/
theorem isPullback_projection (P : FourierPointDatum k ℓ) :
    IsPullback P.q P.π (P.Z ↘ Spec (CommRingCat.of k)) (affineLine k ↘ Spec (CommRingCat.of k)) := by
  have h := P.isPullback.paste_vert (IsPullback.of_hasPullback
    (affineLine k ↘ Spec (CommRingCat.of k)) (affineLine k ↘ Spec (CommRingCat.of k)))
  change IsPullback P.q (P.i' ≫ affinePlane.snd k)
    (P.i ≫ affineLine k ↘ Spec (CommRingCat.of k)) _ at h
  rwa [comp_over, P.comp_snd] at h

/-- The compactly supported direct image of the coefficient sheaf lies in degree zero. -/
theorem nonempty_iso_punctual_toComplex (P : FourierPointDatum k ℓ) :
    Nonempty (P.punctual ≅ WeilSheaf.toComplex.obj ((WeilSheaf.lowerStar P.i).obj P.sheaf)) := by
  have : LocallyOfFiniteType (P.Z ↘ Spec (CommRingCat.of k)) := by
    rw [← comp_over P.i]
    infer_instance
  obtain ⟨e⟩ := WeilComplex.nonempty_derivedLowerShriekIsoDerivedLowerStar P.i
    (WeilSheaf.toComplex.obj P.sheaf)
  refine WeilComplex.nonempty_iso_of_homologySheaf_iso 0
    (K := P.punctual) (L := WeilSheaf.toComplex.obj ((WeilSheaf.lowerStar P.i).obj P.sheaf))
    ?_ (fun n hn ↦ WeilComplex.isZero_homologySheaf_singleComplex hn _)
    ((WeilComplex.homologySheaf 0).mapIso e ≪≫
      WeilSheaf.homologySheafZeroDerivedLowerStarIso P.i P.sheaf ≪≫
      (WeilSheaf.toComplexCompHomologySheafIso.app _).symm)
  intro n hn
  rcases hn.lt_or_gt with hn | hn
  · exact WeilSheaf.isZero_homologySheaf_derivedLowerShriek_of_neg P.sheaf hn
  · obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le hn.le
    exact isZero_higherLowerShriek_of_quasiFinite P.i r (by exact_mod_cast hn) P.sheaf

/-- A simple Weil sheaf with finite support, placed in degree zero, has punctual Fourier type. -/
theorem isPunctualFourierType_toComplex (G : WeilSheaf k ℓ (affineLine k))
    [Simple G] (hG : G.support.Finite) :
    IsPunctualFourierType k ℓ (WeilSheaf.toComplex.obj G) := by
  obtain ⟨V, hV, hVS⟩ := affineLine.exists_opens_dense_compl_finite _ hG
  have hz : IsZero ((WeilSheaf.upperStar V.ι).obj G) := by
    refine WeilSheaf.isZero_upperStar_of_forall_notMem_support V.ι G fun y hy ↦ ?_
    refine hVS _ hy ?_
    rw [← Scheme.Opens.range_ι]
    exact ⟨y.1, rfl⟩
  have : IsDominant V.ι := ⟨by rwa [DenseRange, Scheme.Opens.range_ι]⟩
  have : TopologicalSpace.NoetherianSpace (affineLine k) := by
    have := LocallyOfFiniteType.isLocallyNoetherian (affineLine k ↘ Spec (CommRingCat.of k))
    have : IsNoetherian (affineLine k) := {}
    infer_instance
  have : TopologicalSpace.NoetherianSpace V := V.ι.isOpenEmbedding.isInducing.noetherianSpace
  have : QuasiCompact V.ι := ⟨fun _ _ _ ↦ TopologicalSpace.NoetherianSpace.isCompact _⟩
  obtain ⟨Z, _, i, _, _, _, _, hi⟩ :=
    exists_isReduced_isClosedImmersion_range_eq_compl V.ι
  let E := (WeilSheaf.upperStar i).obj G
  let P := ofClosedImmersion i E
  let K := WeilSheaf.toComplex.obj G
  obtain ⟨_, β, _, hT⟩ := WeilComplex.exists_distTriang_derivedLowerShriek_openClosed_comp
    V.ι i hi (𝟙 _) V.ι i (Category.comp_id _) (Category.comp_id _) K
  have h₁ : IsZero ((WeilComplex.derivedLowerShriek k ℓ V.ι).obj
      ((WeilComplex.upperStar V.ι).obj K)) :=
    (WeilComplex.derivedLowerShriek k ℓ V.ι).map_isZero
      ((WeilSheaf.toComplex.map_isZero hz).of_iso ((WeilSheaf.toComplexCompUpperStarIso V.ι).app G))
  have : IsIso β := (Triangle.isZero₁_iff_isIso₂ _ hT).1 h₁
  obtain ⟨eId⟩ := WeilComplex.nonempty_derivedLowerShriekIdIso (affineLine k) K
  let e : K ≅ P.punctual := eId.symm ≪≫ asIso β ≪≫
    (WeilComplex.derivedLowerShriek k ℓ i).mapIso ((WeilSheaf.toComplexCompUpperStarIso i).app G)
  have hS : Simple ((WeilSheaf.lowerStar i).obj E) :=
    Simple.of_iso
      (WeilSheaf.toComplex.preimageIso (e ≪≫ P.nonempty_iso_punctual_toComplex.some)).symm
  let adj := WeilSheaf.upperStarLowerStarAdjunction (k₀ := k) (l := ℓ) i
  have : IsIso adj.counit := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro F
    have : IsIso (adj.counit.app F).hom.hom.f := by
      change IsIso ((Endofunctor.IsoAlgebra.forget _).map
        ((ProEtaleWeilSheaf.upperStarLowerStarAdjunction k ℓ i).counit.app F.obj))
      infer_instance
    exact WeilSheaf.isIso_of_isIso_hom_hom_f _
  let : (WeilSheaf.lowerStar (k₀ := k) (l := ℓ) i).IsRightAdjoint := adj.isRightAdjoint
  let ff := adj.fullyFaithfulROfIsIsoCounit
  let := ff.full
  let := ff.faithful
  exact ⟨P, (WeilSheaf.lowerStar i).simple_of_simple_obj E, ⟨e⟩⟩

/-- Fourier transform of the punctual complex of a closed point datum. -/
theorem nonempty_iso_fourier_punctual (P : FourierPointDatum k ℓ)
    (ψ : AddChar k (PadicAlgCl ℓ)) :
    Nonempty ((fourierTransform ψ).obj P.punctual ≅ P.kernelType ψ) :=
  WeilSheaf.nonempty_iso_fourierTransform_derivedLowerShriek_of_isPullback ψ
    P.i P.q P.i' P.π P.comp_snd P.isPullback P.sheaf

/-- Fourier transform of the kernel complex of a closed point datum. -/
theorem nonempty_iso_fourier_kernelType (P : FourierPointDatum k ℓ)
    (ψ : AddChar k (PadicAlgCl ℓ)) (hψ : ψ ≠ 1) :
    Nonempty ((fourierTransform ψ).obj (P.kernelType ψ) ≅
      (WeilComplex.tateTwist k ℓ (affineLine k) (-1)).obj
        ((WeilComplex.upperStar (affineLine.neg k)).obj P.punctual)) := by
  let FT := fourierTransform ψ
  let R := WeilComplex.upperStar (k₀ := k) (l := ℓ) (affineLine.neg k)
  let T := WeilComplex.tateTwist k ℓ (affineLine k) (-1)
  obtain ⟨e⟩ := P.nonempty_iso_fourier_punctual ψ
  obtain ⟨eInv⟩ := nonempty_iso_fourierTransform_comp_self ψ hψ
  let eShift : ((R.obj ((T.obj P.punctual)⟦(-2 : ℤ)⟧))⟦(1 : ℤ)⟧)⟦(1 : ℤ)⟧ ≅
      R.obj (T.obj P.punctual) :=
    (shiftFunctor _ (1 : ℤ)).mapIso ((shiftFunctor _ (1 : ℤ)).mapIso
      ((R.commShiftIso (-2 : ℤ)).app (T.obj P.punctual))) ≪≫
    (shiftFunctorAdd' _ (1 : ℤ) 1 2 (by norm_num)).symm.app _ ≪≫
    (shiftFunctorAdd' _ (-2 : ℤ) 2 0 (by norm_num)).symm.app _ ≪≫
    (shiftFunctorZero _ ℤ).app _
  exact ⟨FT.mapIso e.symm ≪≫ eInv.app P.punctual ≪≫ eShift ≪≫
    (WeilComplex.tateTwistCompUpperStarIso (affineLine.neg k) (-1)).app P.punctual⟩

end Langlands.Henniart.Laumon.FourierPointDatum
