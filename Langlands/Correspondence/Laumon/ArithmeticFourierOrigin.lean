import Langlands.Correspondence.Laumon.TameFourier
import Langlands.Correspondence.Laumon.ArithmeticArtinSchreierZero
import WeilConjectures.AlgebraicGeometry.CondensedArtinSchreierPullback
import WeilConjectures.PoincareDuality.ProjectionFormula
import WeilConjectures.TraceFormula.Dualizing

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

section Punctual

variable (k : Type u) [Field k]

/-- The inclusion of `{0} × A'`, viewed over the arithmetic base. -/
private def originFirstFibre : fourierLine k ⟶ fourierPlane k :=
  Over.homMk (affineLine.zeroFibre k) (by
    change affineLine.zeroFibre k ≫ affinePlane.fst k ≫ affineLine k ↘ Specₖ[k] = _
    rw [affineLine.zeroFibre_fst_assoc, affineLine.zero_over, Category.comp_id]
    rfl)

private instance : IsProper (originFirstFibre k).left :=
  inferInstanceAs (IsProper (affineLine.zeroFibre k))

private theorem isPullback_originFirstFibre :
    IsPullback (originFirstFibre k) (fourierLineStructure k) (fourierFirstProjection k)
      (fourierOrigin k) :=
  IsPullback.of_map (Over.forget Specₖ[k]) (Over.OverMorphism.ext affineLine.zeroFibre_fst)
    affineLine.isPullback_zeroFibre.flip

private theorem originFirstFibre_comp_snd :
    originFirstFibre k ≫ fourierSecondProjection k = 𝟙 (fourierLine k) :=
  Over.OverMorphism.ext affineLine.zeroFibre_snd

variable [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

private theorem nonempty_iso_pullback_fourierKernel_originFirstFibre
    (ψ : AddChar k (PadicAlgCl ℓ)) :
    Nonempty ((boundedConstructibleUpperStar 𝐐[ℓ] ℓ (originFirstFibre k)).obj
      (arithmeticFourierKernel k ℓ ψ) ≅ 𝟙_ _) := by
  let : (affinePlane k).Over Specₖ[k] :=
    ⟨affinePlane.fst k ≫ affineLine k ↘ Specₖ[k]⟩
  have : (affineLine.zeroFibre k).IsOver Specₖ[k] := ⟨(originFirstFibre k).w⟩
  let b := AffineSpace.stdPairing PUnit.{u + 1} Specₖ[k]
  have hb : (affineLine.zeroFibre k).appTop b = 0 := by
    change (affineLine.zeroFibre k).appTop (AffineSpace.stdPairing PUnit.{u + 1} Specₖ[k]) = 0
    rw [AffineSpace.stdPairing, Finset.univ_unique, Finset.sum_singleton]
    exact affineLine.zeroFibre_appTop_mul
  obtain ⟨e⟩ := nonempty_iso_condensedArtinSchreierSheafOf_derivedPullback 𝐐[ℓ] k
    (affineLine.zeroFibre k) (condensedFourierCharacter k ℓ ψ) b
  rw [hb] at e
  have hq : IsUnit (Fintype.card k : MonObj.Γ (Profinite.padicAlgClRingObj.{u} ℓ)) := by
    have h : IsUnit (Fintype.card k : PadicAlgCl ℓ) :=
      isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    simpa only [map_natCast] using h.map (Profinite.PadicAlgCl.constRingHom.{u} ℓ)
  let := hq.invertible
  obtain ⟨ez⟩ := nonempty_iso_condensedArtinSchreierSheafOf_zero 𝐐[ℓ] k (affineLine k)
    (condensedFourierCharacter k ℓ ψ)
  refine ⟨(ObjectProperty.fullyFaithfulι _).preimageIso ?_⟩
  exact e ≪≫ (DerivedCategory.singleFunctor _ 0).mapIso ez

/-- The arithmetic Fourier transform of the punctual unit at the origin is the shifted
unit on the dual affine line. The formula holds for every additive character. The
isomorphism depends on a chosen trivialization of the restriction of the Fourier kernel to
`{0} × A'`. -/
def arithmeticFourierPunctualIso (ψ : AddChar k (PadicAlgCl ℓ)) :
    (boundedConstructibleArithmeticFourier k ℓ ψ).obj
      ((boundedConstructibleLowerStarOfIsProper ℓ (fourierOrigin k)).obj (𝟙_ _)) ≅
        (shiftFunctor _ (1 : ℤ)).obj (𝟙_ _) := by
  let origin := fourierOrigin k
  let i := originFirstFibre k
  let p₁ := fourierFirstProjection k
  let p₂ := fourierSecondProjection k
  let s := fourierLineStructure k
  let L := arithmeticFourierKernel k ℓ ψ
  let D := boundedConstructibleLowerShriek ℓ i
  let P := boundedConstructibleLowerShriekOfCompactification ℓ (f := p₂)
    (fourierProjectionCompactification k)
  have : IsProper origin.left := inferInstanceAs (IsProper (fourierOrigin k).left)
  have : IsProper i.left := inferInstanceAs (IsProper (originFirstFibre k).left)
  have sq : IsPullback s i origin p₁ := (isPullback_originFirstFibre k).flip
  have := isIso_boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq
  let e₁ : (boundedConstructibleUpperStar 𝐐[ℓ] ℓ p₁).obj
      ((boundedConstructibleLowerStarOfIsProper ℓ origin).obj (𝟙_ _)) ≅ D.obj (𝟙_ _) :=
    (boundedConstructibleUpperStar 𝐐[ℓ] ℓ p₁).mapIso
        ((boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ origin).symm.app _) ≪≫
      (asIso (boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq)).app _ ≪≫
      D.mapIso (Functor.Monoidal.εIso (boundedConstructibleUpperStar 𝐐[ℓ] ℓ s)).symm
  let eL := (nonempty_iso_pullback_fourierKernel_originFirstFibre k ℓ ψ).some
  let e₂ : D.obj (𝟙_ _) ⊗ L ≅ D.obj (𝟙_ _) :=
    asIso (boundedConstructibleExceptionalProjectionMorphism ℓ i (𝟙_ _) L) ≪≫
      D.mapIso ((λ_ _) ≪≫ eL)
  let e₃ : P.obj (D.obj (𝟙_ _)) ≅ 𝟙_ _ :=
    (boundedConstructibleLowerShriekOfCompactificationIso'_padicAlgCl ℓ
      (fourierProjectionCompactification k) (compactificationOverField p₂)).app _ ≪≫
      (boundedConstructibleLowerShriekComp_padicAlgCl ℓ i p₂).symm.app _ ≪≫
      eqToIso (congrArg (fun f ↦ (boundedConstructibleLowerShriek ℓ f).obj (𝟙_ _))
        (originFirstFibre_comp_snd k)) ≪≫
      (boundedConstructibleLowerShriekId ℓ (fourierLine k)).app _
  exact (shiftFunctor _ (1 : ℤ)).mapIso (P.mapIso
    ((tensorRight L).mapIso e₁ ≪≫ e₂) ≪≫ e₃)

/-- The arithmetic Fourier transform of the punctual unit at the origin is isomorphic to the
shifted unit on the dual affine line, for every additive character. -/
theorem arithmeticFourier_punctual (ψ : AddChar k (PadicAlgCl ℓ)) :
    Nonempty ((boundedConstructibleArithmeticFourier k ℓ ψ).obj
      ((boundedConstructibleLowerStarOfIsProper ℓ (fourierOrigin k)).obj (𝟙_ _)) ≅
        (shiftFunctor _ (1 : ℤ)).obj (𝟙_ _)) :=
  ⟨arithmeticFourierPunctualIso k ℓ ψ⟩

end Punctual

end Langlands.Henniart.Laumon
