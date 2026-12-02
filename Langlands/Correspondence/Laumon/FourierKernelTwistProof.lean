import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.FourierKernelLine
import Langlands.Correspondence.Laumon.TensorLineMonodromy
import Langlands.Correspondence.Laumon.CohomologySheafTensorFlat
import Langlands.Correspondence.Laumon.CurvePerverseLocalTerms

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

/-- Proof of `FourierKernelTwistStatement`. -/
theorem fourierKernelTwist : FourierKernelTwistStatement.{u} := by
  intro k _ _ ℓ _ _ ψ a K
  let L := fourierFibreKernel k ℓ ψ a
  let B₀ := condensedArtinSchreierSheafOf (Profinite.padicAlgClRingObj ℓ) k (fourierLine k).left
    (condensedFourierCharacter k ℓ ψ) (linearFunction k a)
  have hB : ObjectProperty.flat B₀ := condensedArtinSchreierSheafOf_flat _ ψ _
  obtain ⟨eB⟩ := nonempty_fourierFibreKernel_obj_iso_fourierLine (k := k) (ℓ := ℓ) ψ a
  have hstalk : ∀ (i : ℤ) (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
      (t : Spec (.of Ω) ⟶ (fourierLine k).left),
      geometricStalkDimension (curveCohomologySheaf ℓ (fourierLine k).left (K ⊗ L) i) t =
        geometricStalkDimension (curveCohomologySheaf ℓ (fourierLine k).left K i) t :=
    fun i Ω _ _ t ↦ geometricStalkDimension_curveCohomologySheaf_tensor ℓ (X := fourierLine k)
      K L B₀ hB eB i t
      (nonempty_upperStar_condensedArtinSchreierSheafOf_iso_unit _ ψ _ Ω t).some
  have hgen : genericRank ℓ (fourierLine k).left (K ⊗ L) = genericRank ℓ (fourierLine k).left K := by
    refine finsum_congr fun i ↦ ?_
    exact congrArg (fun m : ℕ => (i.negOnePow : ℤ) * (m : ℤ))
      ((genericStalk_finrank_eq ℓ (fourierLine k).left _).trans
        ((hstalk i _ (genericGeometricPoint (fourierLine k).left)).trans
          (genericStalk_finrank_eq ℓ (fourierLine k).left _).symm))
  refine ⟨hgen, fun z ↦ ?_, fun n ↦ ?_⟩
  · have hsr : stalkRank k ℓ (fourierLine k) (K ⊗ L) z = stalkRank k ℓ (fourierLine k) K z :=
      finsum_congr fun i ↦ by
        rw [stalkDimension_eq_geometricStalkDimension k ℓ (fourierLine k) _ i z _
            ((fourierLine k).hom.geometricFiberPointOfFinitePoint_comp_geometricFiberProj_base z),
          stalkDimension_eq_geometricStalkDimension k ℓ (fourierLine k) _ i z _
            ((fourierLine k).hom.geometricFiberPointOfFinitePoint_comp_geometricFiberProj_base z),
          hstalk]
    have : IsLocallyNoetherian (fourierLine k).left :=
      LocallyOfFiniteType.isLocallyNoetherian (fourierLine k).hom
    have : CompactSpace (fourierLine k).left :=
      QuasiCompact.compactSpace_of_compactSpace (fourierLine k).hom
    have : IsNoetherian (fourierLine k).left := {}
    have hSmooth' : SmoothOfRelativeDimension 1 (affineLine k ↘ Spec (.of k)) := by
      simpa using AffineSpace.smoothOfRelativeDimension_over PUnit.{u + 1} (Spec (.of k))
    have : SmoothOfRelativeDimension 1 ((fourierLine k).left ↘ Spec (.of k)) := hSmooth'
    have hsw : localSwanTerm (fourierLine k).left ℓ (K ⊗ L) z =
        localSwanTerm (fourierLine k).left ℓ K z :=
      localSwanTerm_eq_of_iso_tensor_line ℓ k (natCast_ne_zero_of_ringChar_ne k Fact.out Fact.out)
        (fourierLine k).left
        (fun i ↦ nonempty_curveCohomologySheaf_tensor_iso ℓ (X := fourierLine k) K L B₀ hB eB i)
        (isAdicLisseSheaf_condensedArtinSchreierSheafOf _ ψ _)
        (fun Ω _ _ s ↦ finrank_geometricStalkFunctor_condensedArtinSchreierSheafOf _ ψ _ Ω s)
        z (isClosed_singleton_of_mem_finitePoints (fourierLine k) z.2)
    unfold totalConductor
    rw [hgen, hsr, hsw]
  · obtain ⟨e⟩ := nonempty_curveCohomologySheaf_tensor_iso ℓ (X := fourierLine k) K L B₀ hB eB n
    obtain ⟨e₀⟩ := nonempty_curveCohomologySheaf_fourierFibreKernel_zero_iso (k := k) (ℓ := ℓ) ψ a
    exact infinityMonodromy_equiv_tprod_of_iso k ℓ K (K ⊗ L) L n
      (e ≪≫ whiskerLeftIso _ e₀.symm)

end Langlands.Henniart.Laumon
