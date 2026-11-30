import Langlands.Correspondence.Laumon.FourierTypes.ClosedPoint
import Langlands.Correspondence.Laumon.FourierTypesExceptional

/-!
# The three Fourier types from the exceptional morphism
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace Langlands.Henniart.Laumon

section

variable {k : Type u} [Field k] [Finite k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  {ψ : AddChar k (PadicAlgCl ℓ)}

private theorem middleExtension_hom_punctual_eq_zero (D : WeilSheaf.LisseOnDenseOpen k ℓ)
    (P : FourierPointDatum k ℓ) (f : D.middleExtension ⟶ P.punctual) : f = 0 := by
  refine (WeilComplex.homologySheaf_map_bijective (K := D.middleExtension) (L := P.punctual) 0
    (fun n hn ↦ WeilComplex.isZero_homologySheaf_shift_one_toComplex D.directImage (by omega))
    (fun n hn ↦ WeilSheaf.isZero_homologySheaf_derivedLowerShriek_of_neg P.sheaf hn)).1 ?_
  change (WeilComplex.homologySheaf 0).map f = (WeilComplex.homologySheaf 0).map 0
  rw [Functor.map_zero]
  exact (WeilComplex.isZero_homologySheaf_shift_one_toComplex D.directImage
    (by norm_num)).eq_of_src _ _

private theorem exists_nonzero_hom_fourier_punctual
    (D : WeilSheaf.LisseOnDenseOpen k ℓ) {P : FourierPointDatum k ℓ}
    {f : D.directImage ⟶ P.kernelSheaf ψ} (hf : f ≠ 0) :
    ∃ g : D.middleExtension ⟶ (fourierTransform ψ).obj P.punctual, g ≠ 0 := by
  obtain ⟨e⟩ := P.nonempty_iso_fourier_punctual ψ
  let inv : WeilSheaf.toShiftedComplex.obj (P.kernelSheaf ψ) ⟶ _ := e.inv
  have : IsIso inv := inferInstanceAs (IsIso e.inv)
  refine ⟨WeilSheaf.toShiftedComplex.map f ≫ inv, fun hzero ↦ ?_⟩
  have hmap : WeilSheaf.toShiftedComplex.map f = 0 := by
    apply (cancel_mono inv).1
    rw [zero_comp]
    exact hzero
  exact hf (WeilSheaf.toShiftedComplex.map_eq_zero_iff.1 hmap)

/-- A nonzero map from an irreducible middle extension to the kernel complex forces it to
have kernel type. -/
theorem isKernelFourierType_of_nonzero_directImage_hom (hψ : ψ ≠ 1)
    (D : WeilSheaf.LisseOnDenseOpen k ℓ) (hD : D.sheaf.IsIrreducibleLisse)
    {P : FourierPointDatum k ℓ} {f : D.directImage ⟶ P.kernelSheaf ψ} (hf : f ≠ 0) :
    IsKernelFourierType k ℓ ψ D.middleExtension := by
  have := isEquivalence_fourierTransform ψ hψ
  let FT := fourierTransform ψ
  let perv := WeilComplex.curvePerverse (k₀ := k) (l := ℓ)
  have hPerv : perv.inverseImage FT.asEquivalence.functor = perv :=
    funext fun K ↦ propext (isCurvePerverse_fourierTransform_obj_iff ψ hψ K)
  let Φ := FT.asEquivalence.congrFullSubcategory hPerv
  let M : perv.FullSubcategory := ⟨D.middleExtension, D.isCurvePerverse_middleExtension⟩
  let K := Φ.inverse.obj M
  have : Simple M := D.simple_middleExtension hD
  have hK : Simple K := simple_obj Φ.inverse M
  let eK : FT.obj K.obj ≅ D.middleExtension := perv.ι.mapIso (Φ.counitIso.app M)
  obtain ⟨g, hg⟩ := exists_nonzero_hom_fourier_punctual D hf
  obtain ⟨g', hg'⟩ := FT.map_surjective (eK.hom ≫ g)
  rcases (WeilComplex.simple_iff K).1 hK with ⟨G, hG, hSupp, ⟨eG⟩⟩ | ⟨D', _, ⟨eD'⟩⟩
  · obtain ⟨Q, hQ, ⟨eQ⟩⟩ := FourierPointDatum.isPunctualFourierType_toComplex G hSupp
    obtain ⟨eFourier⟩ := Q.nonempty_iso_fourier_punctual ψ
    exact ⟨Q, hQ, ⟨eK.symm ≪≫ FT.mapIso (eG ≪≫ eQ) ≪≫ eFourier⟩⟩
  · exfalso
    have hzero := middleExtension_hom_punctual_eq_zero D' P (eD'.inv ≫ g')
    have hg'zero : g' = 0 := by rwa [← cancel_epi eD'.inv, comp_zero]
    apply hg
    rw [← cancel_epi eK.hom, comp_zero, ← hg', hg'zero, Functor.map_zero]

private theorem isNonexceptionalFourierType_fourierTransform_of_exceptionalMorphism
    (hExceptional : ExceptionalKernelMorphismStatement.{u}) (hψ : ψ ≠ 1)
    (K : WeilComplex k ℓ (affineLine k)) (hK : IsNonexceptionalFourierType k ℓ ψ K) :
    IsNonexceptionalFourierType k ℓ ψ ((fourierTransform ψ).obj K) := by
  obtain ⟨D, hD, hne, ⟨e⟩⟩ := hK
  obtain ⟨D', hD', ⟨e'⟩⟩ := exists_middleExtension_fourierTransform ψ hψ D hD hne
  refine ⟨D', hD', ?_, ⟨(fourierTransform ψ).mapIso e ≪≫ e'⟩⟩
  intro a ha
  obtain ⟨P, f, hf⟩ := hExceptional k ℓ ψ hψ D' a hD' ha
  obtain ⟨g, hg⟩ := exists_nonzero_hom_fourier_punctual D' hf
  have := isEquivalence_fourierTransform ψ hψ
  obtain ⟨g', hg'⟩ := (fourierTransform ψ).map_surjective (e'.hom ≫ g)
  apply hg
  rw [← cancel_epi e'.hom, comp_zero, ← hg',
    middleExtension_hom_punctual_eq_zero D P g', Functor.map_zero]

end

/-- The existence of a nonzero kernel morphism for each exceptional constituent implies the
three Fourier types and their exchange. -/
def WeilFourierTypeExchangeReduction : Prop :=
  ExceptionalKernelMorphismStatement.{u} → WeilFourierTypeExchangeStatement.{u}

theorem weilFourierTypeExchange_of_exceptionalKernelMorphism : WeilFourierTypeExchangeReduction.{u} := by
  classical
  intro hExceptional k _ _ ℓ _ _ ψ hψ
  refine ⟨?_, fun P ↦ P.nonempty_iso_fourier_punctual ψ,
    fun P ↦ P.nonempty_iso_fourier_kernelType ψ hψ,
    isNonexceptionalFourierType_fourierTransform_of_exceptionalMorphism hExceptional hψ⟩
  intro K hK
  rcases (WeilComplex.simple_iff K).1 hK with ⟨G, hG, hSupp, ⟨e⟩⟩ | ⟨D, hD, ⟨e⟩⟩
  · obtain ⟨P, hP, ⟨eP⟩⟩ := FourierPointDatum.isPunctualFourierType_toComplex G hSupp
    exact .inl ⟨P, hP, ⟨e ≪≫ eP⟩⟩
  · by_cases hne : D.sheaf.IsNonexceptional ψ D.j
    · exact .inr (.inr ⟨D, hD, hne, ⟨e⟩⟩)
    · obtain ⟨a, ha⟩ := not_forall.mp hne
      obtain ⟨P, f, hf⟩ := hExceptional k ℓ ψ hψ D a hD (not_not.mp ha)
      obtain ⟨Q, hQ, ⟨eQ⟩⟩ := isKernelFourierType_of_nonzero_directImage_hom hψ D hD hf
      exact .inr (.inl ⟨Q, hQ, ⟨e ≪≫ eQ⟩⟩)

end Langlands.Henniart.Laumon
