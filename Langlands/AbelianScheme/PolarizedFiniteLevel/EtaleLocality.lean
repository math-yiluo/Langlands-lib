import Langlands.AbelianScheme.PolarizedFiniteLevel.ZariskiLocality
import Langlands.AbelianScheme.PolarizedFiniteLevel.Degree
import Langlands.AbelianScheme.IsogenySpecialization
import Langlands.AlgebraicGeometry.Morphisms.FpqcFiniteDescent
import Langlands.AlgebraicGeometry.SchemeFlatPropertyDescent
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! # Étale locality of polarizations -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AbelianScheme.PolarizedFiniteLevel

open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard

variable {B U : Scheme.{u}} (p : U ⟶ B) [Etale p] [Surjective p]

/-- Every point of the base with values in an algebraically closed field lifts along a
surjective étale map. -/
theorem exists_lift_of_etale_surjective (K : Type u) [Field K] [IsAlgClosed K]
    (s : Spec (CommRingCat.of K) ⟶ B) : ∃ s' : Spec (CommRingCat.of K) ⟶ U, s' ≫ p = s := by
  have : JacobsonSpace ↥(pullback p s) := LocallyOfFiniteType.jacobsonSpace (pullback.snd p s)
  obtain ⟨y, -⟩ := (pullback.snd p s).surjective (default : PrimeSpectrum K)
  have hne : (Set.univ : Set ↥(pullback p s)).Nonempty := ⟨y, trivial⟩
  obtain ⟨x, -, hx⟩ := nonempty_inter_closedPoints hne isOpen_univ.isLocallyClosed
  refine ⟨pointOfClosedPoint (pullback.snd p s) x hx ≫ pullback.fst p s, ?_⟩
  rw [Category.assoc, pullback.condition, pointOfClosedPoint_comp_assoc]

/-- Being an isogeny descends along a surjective étale base change. -/
theorem isIsogeny_of_etale_baseChange {A C : AbelianScheme B} (f : A ⟶ C)
    (h : IsIsogeny ((AbelianScheme.baseChange p).map f)) : IsIsogeny f := by
  obtain ⟨h₁, h₂, h₃⟩ := (isIsogeny_iff _).1 h
  have sq := (hom_baseChange_isPullback p f).flip
  have hQ : (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{u})
      (pullback.fst C.X.hom p) :=
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  have : MorphismProperty.DescendsAlong (@IsFinite) (@Surjective ⊓ @Flat ⊓ @QuasiCompact) :=
    SchemeFlatPropertyDescent.finite_descendsAlong_fpqc
  refine (isIsogeny_iff f).2 ⟨?_, ?_, ?_⟩
  · exact MorphismProperty.of_isPullback_of_descendsAlong (P := @IsFinite)
      (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) sq hQ h₁
  · exact MorphismProperty.of_isPullback_of_descendsAlong (P := @Flat)
      (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) sq hQ h₂
  · exact MorphismProperty.of_isPullback_of_descendsAlong (P := @Surjective)
      (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) sq hQ h₃

/-- A dual-valued map is a polarization if its pullback along a surjective étale map is. -/
theorem DualWitness.isPolarization_of_etale (P : Prerequisites.{u}) {A : AbelianScheme B}
    (W : DualWitness A) (lam : A ⟶ W.dual P)
    (h : (W.pullback P p).IsPolarization P (W.pullbackMap P p (W.pullback P p) lam)) :
    W.IsPolarization P lam := by
  refine ⟨?_, ?_⟩
  · apply isIsogeny_of_etale_baseChange p
    have h1 : IsIsogeny ((AbelianScheme.baseChange p).map lam ≫
        (W.baseChangeIso P p (W.pullback P p)).hom) := h.1
    have h2 := h1.comp (isIsogeny_of_iso (W.baseChangeIso P p (W.pullback P p)).symm)
    rwa [Iso.symm_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id] at h2
  · intro K _ _ s
    obtain ⟨s', rfl⟩ := exists_lift_of_etale_surjective p K s
    have hi : HasFieldAmpleMumfordPresentation P.preservation P.square P.universality K
        ((AbelianScheme.baseChange s').obj ((AbelianScheme.baseChange p).obj A))
        (hasDualScheme_baseChange P.universality s' _
          (hasDualScheme_baseChange P.universality p A W.hasDual))
        (dualBaseChangeMap _ (hasDualScheme_baseChange P.universality p A W.hasDual)
          P.universality s'
          (dualBaseChangeMap A W.hasDual P.universality p (groupHom lam).hom.hom)) :=
      (congrArg (fun f : ((AbelianScheme.baseChange p).obj A).X ⟶
          dualScheme _ (hasDualScheme_baseChange P.universality p A W.hasDual) =>
          HasFieldAmpleMumfordPresentation P.preservation P.square P.universality K _ _
            (dualBaseChangeMap _ _ P.universality s' f))
        (DualWitness.parameterMap_pullbackMap P W p (W.pullback P p) lam)).mp
        (h.2 K s')
    refine (congrArg (HasFieldAmpleMumfordPresentation P.preservation P.square P.universality K
      ((AbelianScheme.baseChange (s' ≫ p)).obj A)
      (hasDualScheme_baseChange P.universality (s' ≫ p) A W.hasDual))
      (dualBaseChangeMap_comp P.stability P.universality p s' A W.hasDual
        (groupHom lam).hom.hom)).mpr ?_
    exact hasFieldAmpleMumfordPresentation_iso P.preservation P.square P.universality
      P.stability K (AbelianScheme.baseChangeCompIso p s' A) _ _ _ hi

end Langlands.AbelianScheme.PolarizedFiniteLevel
