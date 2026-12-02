import Langlands.Cohomology.EtaleSmoothProperInertia.Statement
import Langlands.Cohomology.EtaleSmoothProperInertia.StrictlyLocalModel
import Langlands.Cohomology.EtaleSmoothProperInertia.InertiaFixedRing
import Langlands.Geometry.EtaleCoefficientDiagramPullback

/-!
# Inertia acts trivially on the cohomology of a variety with a smooth proper model: proof

See `Proof.md`.
-/

noncomputable section

universe wS wR

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain
open Langlands.Geometry EtaleInverseImage EtaleDerivedSections EtaleDerivedGlobalPullback
open Langlands.Shimura.DecompositionGroupAction Langlands.GaloisRepresentation

set_option autoImplicit false

namespace Langlands.Cohomology.EtaleSmoothProperInertia

/-- **Smooth and proper good reduction kills inertia.** Proof of
`SmoothProperModelInertiaStatement`: the restriction `σ` of a local inertia element fixes a
strictly henselian ring `A` between `O_(v)` and `F̄`, so `g σ` fixes the map from `X̄` to
`𝒳 ×_{O_(v)} A`, from which every class of `X̄` is pulled back by smooth proper specialization;
the coefficient map is then moved from `π⁻¹ M` to `(π ≫ j)⁻¹ 𝓜`. -/
theorem smoothProperModelInertia : SmoothProperModelInertiaStatement.{wS, wR} := by
  intro F _ _ v X 𝒳 Xbar s f j _ _ hj π sbar hπ g hgπ hgs R _ 𝓜 N h𝓜 hN hNv M ⟨e⟩ _ _ q i
  obtain ⟨A, _, _, φ, ι, hcomp, hfix⟩ := exists_strictlyHenselian_inertiaFixed v
  set σ := localRestriction v
    (chosenClosureEmbedding (NumberField.FinitePlace.embedding (K := F) v)) i.val
  have hspec : Spec.map (CommRingCat.ofHom (ι.comp φ)) =
      Spec.map (CommRingCat.ofHom (algebraMap F (AlgebraicClosure F))) ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap (HeightOneSpectrum.valuationSubringAtPrime F v) F)) := by
    rw [hcomp, ← Spec.map_comp]
    rfl
  have big : IsPullback (π ≫ j) sbar f (Spec.map (CommRingCat.ofHom (ι.comp φ))) := by
    rw [hspec]
    exact hπ.paste_horiz hj
  have hN₀ : N ≠ 0 := by
    rintro rfl
    exact hNv (by simp)
  have hNO : IsUnit (N : HeightOneSpectrum.valuationSubringAtPrime F v) := by
    have h := IsLocalization.map_units (HeightOneSpectrum.valuationSubringAtPrime F v)
      (⟨(N : NumberField.RingOfIntegers F), hNv⟩ : v.asIdeal.primeCompl)
    simpa only [map_natCast] using h
  have hgπj : g σ ≫ π ≫ j = π ≫ j := by rw [reassoc_of% (hgπ σ)]
  have key := cohomologyPullbackWithCoefficients_eq_id_of_strictlyHenselian φ ι f (π ≫ j) sbar big
    (g σ) hgπj σ.toRingHom (hgs σ) (hfix i.val i.2) R 𝓜 N hN₀ hNO h𝓜 hN q
  have hj' := (cohomologyPullbackWithCoefficients_eq_id_iff_of_comm R (g σ)
    ((projectionInverseImageIso R π π (g σ) (hgπ σ)).hom.app ((inverseImage j R).obj 𝓜))
    ((projectionInverseImageIso R (π ≫ j) (π ≫ j) (g σ) hgπj).hom.app 𝓜)
    ((projectionInverseImageIso R j (π ≫ j) π rfl).app 𝓜)
    (projectionInverseImageIso_paste R j (π ≫ j) (π ≫ j) π (g σ) π rfl hgπj rfl (hgπ σ) 𝓜)
    q).2 key
  exact (cohomologyPullbackWithCoefficients_eq_id_iff_of_comm R (g σ)
    ((projectionInverseImageIso R π π (g σ) (hgπ σ)).hom.app ((inverseImage j R).obj 𝓜))
    ((projectionInverseImageIso R π π (g σ) (hgπ σ)).hom.app M)
    ((inverseImage π R).mapIso e)
    ((projectionInverseImageIso R π π (g σ) (hgπ σ)).hom.naturality e.hom) q).1 hj'

end Langlands.Cohomology.EtaleSmoothProperInertia
