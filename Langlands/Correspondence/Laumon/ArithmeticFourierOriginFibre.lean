import Langlands.Correspondence.Laumon.ArithmeticArtinSchreierZero
import Langlands.Correspondence.Laumon.TameFourier
import WeilConjectures.AlgebraicGeometry.CondensedArtinSchreierPullback
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.LowerShriek.CompactlySupported
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleShift

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

local notation "𝐐[" l "]" => Profinite.padicAlgClRingObj l
local notation "Specₖ[" k "]" => Spec (CommRingCat.of k)

variable (k : Type u) [Field k]

theorem isCompl_fourierOrigin_punctured :
    IsCompl (Set.range (fourierOrigin k).left.base)
      (Set.range (fourierPuncturedInclusion k).left.base) := by
  let S := Spec (CommRingCat.of k)
  let z := AffineSpace.zeroSection PUnit.{u + 1} S
  have hz : IsPullback (𝟙 S) z z (𝟙 (AffineSpace PUnit.{u + 1} S)) :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  have h := range_eq_compl_basicOpen_of_isPullback (𝟙 (AffineSpace PUnit.{u + 1} S)) z (𝟙 S) hz
  rw [Scheme.Hom.id_appTop, CommRingCat.id_apply] at h
  change IsCompl (Set.range z) (Set.range ((affineLine k).basicOpen (lineCoordinate k)).ι.base)
  rw [Scheme.Opens.range_ι]
  change IsCompl (Set.range z) (↑((AffineSpace PUnit.{u + 1} S).basicOpen
    (AffineSpace.coord S PUnit.unit)))
  rw [h]
  exact isCompl_compl.symm

private theorem rationalPointHom_zero : rationalPointHom k 0 = affineLine.zero k := by
  simp [rationalPointHom, affineLine.zero, AffineSpace.zeroSection]
  rfl

private theorem fibreInclusionHom_zero_snd :
    fibreInclusionHom k 0 ≫ affinePlane.snd k =
      (affineLine k ↘ Specₖ[k]) ≫ affineLine.zero k := by
  rw [← rationalPointHom_zero]
  exact pullback.lift_snd _ _ _

private theorem isPullback_fourierOrigin_secondProjection :
    IsPullback (fourierLineStructure k) (fourierFibreInclusion k 0)
      (fourierOrigin k) (fourierSecondProjection k) := by
  refine IsPullback.of_map (Over.forget Specₖ[k])
    (Over.OverMorphism.ext (fibreInclusionHom_zero_snd k).symm) ?_
  change IsPullback (affineLine k ↘ Specₖ[k]) (fibreInclusionHom k 0)
    (affineLine.zero k) (affinePlane.snd k)
  have h : IsPullback (affinePlane.fst k) (affinePlane.snd k)
      (affineLine k ↘ Specₖ[k]) (affineLine k ↘ Specₖ[k]) :=
    IsPullback.of_hasPullback _ _
  have h' : IsPullback (fibreInclusionHom k 0 ≫ affinePlane.fst k)
      (affineLine k ↘ Specₖ[k]) (affineLine k ↘ Specₖ[k])
      (affineLine.zero k ≫ affineLine k ↘ Specₖ[k]) := by
    rw [show fibreInclusionHom k 0 ≫ affinePlane.fst k = 𝟙 _ from pullback.lift_fst _ _ _,
      affineLine.zero_over]
    exact IsPullback.of_horiz_isIso ⟨by simp⟩
  exact (h'.of_right (fibreInclusionHom_zero_snd k) h).flip

variable [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

private theorem nonempty_iso_fourierFibreKernel_zero (ψ : AddChar k (PadicAlgCl ℓ)) :
    Nonempty (fourierFibreKernel k ℓ ψ 0 ≅ 𝟙_ _) := by
  let : (affinePlane k).Over Specₖ[k] :=
    ⟨affinePlane.fst k ≫ affineLine k ↘ Specₖ[k]⟩
  have : (fibreInclusionHom k 0).IsOver Specₖ[k] := ⟨fibreInclusionHom_over k 0⟩
  let b := AffineSpace.stdPairing PUnit.{u + 1} Specₖ[k]
  have hb : (fibreInclusionHom k 0).appTop b = 0 := by
    change (fibreInclusionHom k 0).appTop (AffineSpace.stdPairing PUnit.{u + 1} Specₖ[k]) = 0
    rw [AffineSpace.stdPairing, Finset.univ_unique, Finset.sum_singleton]
    change (fibreInclusionHom k 0).appTop
      ((affinePlane.fst k).appTop (lineCoordinate k) *
        (affinePlane.snd k).appTop (lineCoordinate k)) = 0
    rw [map_mul]
    have hz : (fibreInclusionHom k 0).appTop ((affinePlane.snd k).appTop (lineCoordinate k)) = 0 := by
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, fibreInclusionHom_zero_snd,
        Scheme.Hom.comp_appTop, CommRingCat.comp_apply, affineLine.zero,
        AffineSpace.zeroSection_appTop_coord, map_zero]
    rw [hz, mul_zero]
  obtain ⟨e⟩ := nonempty_iso_condensedArtinSchreierSheafOf_derivedPullback 𝐐[ℓ] k
    (fibreInclusionHom k 0) (condensedFourierCharacter k ℓ ψ) b
  rw [hb] at e
  have hq : IsUnit (Fintype.card k : MonObj.Γ (Profinite.padicAlgClRingObj.{u} ℓ)) := by
    have h : IsUnit (Fintype.card k : PadicAlgCl ℓ) :=
      isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    simpa only [map_natCast] using h.map (Profinite.PadicAlgCl.constRingHom.{u} ℓ)
  let := hq.invertible
  obtain ⟨ez⟩ := nonempty_iso_condensedArtinSchreierSheafOf_zero 𝐐[ℓ] k (affineLine k)
    (condensedFourierCharacter k ℓ ψ)
  exact ⟨(ObjectProperty.fullyFaithfulι _).preimageIso
    (e ≪≫ (DerivedCategory.singleFunctor _ 0).mapIso ez)⟩

omit [Fintype k] in
private theorem fourierOriginFibre_firstProjection :
    fourierFibreInclusion k 0 ≫ fourierFirstProjection k = 𝟙 (fourierLine k) :=
  Over.OverMorphism.ext (pullback.lift_fst _ _ _)

set_option maxHeartbeats 600000 in
/-- The origin fibre of the arithmetic Fourier transform is shifted compact
cohomology of its input, since the kernel at the origin is the unit. -/
def arithmeticFourierOriginFibreIso (ψ : AddChar k (PadicAlgCl ℓ))
    (K : Dᵇc((fourierLine k).left)⟦𝐐[ℓ]⟧) :
    (boundedConstructibleUpperStar 𝐐[ℓ] ℓ (fourierOrigin k)).obj
        ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K) ≅
      (shiftFunctor _ (1 : ℤ)).obj ((boundedConstructibleLowerShriek ℓ (fourierLineStructure k)).obj K) := by
  let L := arithmeticFourierKernel k ℓ ψ
  let p₁ := fourierFirstProjection k
  let p₂ := fourierSecondProjection k
  let f := fourierFibreInclusion k 0
  let p := fourierLineStructure k
  let i := fourierOrigin k
  let I := boundedConstructibleUpperStar 𝐐[ℓ] ℓ i
  let J := boundedConstructibleUpperStar 𝐐[ℓ] ℓ f
  let R := boundedConstructibleLowerShriek ℓ p
  let P := boundedConstructibleLowerShriekOfCompactification ℓ (f := p₂)
    (fourierProjectionCompactification k)
  let K' := (boundedConstructibleUpperStar 𝐐[ℓ] ℓ p₁).obj K
  let M := K' ⊗ L
  let eL := Classical.choice (nonempty_iso_fourierFibreKernel_zero k ℓ ψ)
  have eK : J.obj K' ≅ K :=
    (boundedConstructibleUpperStarComp 𝐐[ℓ] ℓ f p₁).symm.app K ≪≫
      eqToIso (congrArg (fun g ↦ (boundedConstructibleUpperStar 𝐐[ℓ] ℓ g).obj K)
        (fourierOriginFibre_firstProjection k)) ≪≫
      (boundedConstructibleUpperStarId 𝐐[ℓ] ℓ (fourierLine k)).app K
  have eM : J.obj M ≅ K := (Functor.Monoidal.μIso J K' L).symm ≪≫ (eK ⊗ᵢ eL) ≪≫ (ρ_ K)
  have sq := (isPullback_fourierOrigin_secondProjection k).flip
  have := isIso_boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq
  have e : I.obj (P.obj M) ≅ R.obj K :=
    I.mapIso ((boundedConstructibleLowerShriekOfCompactificationIso'_padicAlgCl ℓ
      (fourierProjectionCompactification k) (compactificationOverField p₂)).app M) ≪≫
      (asIso (boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq)).app M ≪≫ R.mapIso eM
  exact (I.commShiftIso (1 : ℤ)).app (P.obj M) ≪≫ (shiftFunctor _ (1 : ℤ)).mapIso e

end Langlands.Henniart.Laumon
