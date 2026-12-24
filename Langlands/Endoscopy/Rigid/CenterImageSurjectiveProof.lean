import Langlands.Endoscopy.Rigid.RefinedCenterStatement
import Langlands.GroupScheme.AlgebraicFundamentalGroupCentralIsogeny
import Langlands.Topology.ComplexCharacterExtension

/-! # Surjectivity on refined centers for a central isogeny -/

noncomputable section
universe u

namespace Langlands.Endoscopy.Rigid

open GroupScheme.AlgebraicFundamentalGroup Multiplicative

/-- An invariant character extends along any injective induced map and the extension
annihilates the augmentation subgroup used to define the refined center. -/
theorem centerImage_surjective_of_injective {F K : Type u} [Field F] [Field K]
    [Algebra F K] [IsSepClosure F K] {X : ReductiveObject F} (hX : X.IsValid K)
    (hi : Function.Injective (fundamentalGroupMap F K X.G X.Gbar hX.reductive hX.reductive_bar X.q))
    (s : ReductiveCenterDual hX) (hs : IsGaloisFixedCenter s) :
    ∃ t : ReductiveDualPlus hX, centerImage t = s := by
  let f := fundamentalGroupMap F K X.G X.Gbar hX.reductive hX.reductive_bar X.q
  obtain ⟨χ, hχ⟩ := Langlands.Topology.exists_complex_character_extension
    f.toAddMonoidHom.toMultiplicative hi s
  let l := (MonoidHom.toAdditiveRight χ).toIntLinearMap
  have hl (m) : l (f m) = Additive.ofMul (s (ofAdd m)) :=
    congrArg Additive.ofMul (DFunLike.congr_fun hχ (ofAdd m))
  have hgal := (algebraicFundamentalGroupMap F K X.G X.Gbar hX.reductive hX.reductive_bar
    (chosenChoice F X.G hX.reductive) (chosenChoice F X.Gbar hX.reductive_bar) X.q).2.2.1
  have hk : augmentationImageRed hX ≤ LinearMap.ker l := by
    apply Submodule.span_le.mpr
    rintro _ ⟨σ, m, rfl⟩
    have hfm : f (fundamentalGroupGalois F X.G K hX.reductive σ m) =
        fundamentalGroupGalois F X.Gbar K hX.reductive_bar σ (f m) := hgal σ m
    change l (fundamentalGroupGalois F X.Gbar K hX.reductive_bar σ (f m) - f m) = 0
    rw [map_sub, ← hfm, hl, hl, hs σ m, sub_self]
  let L := (augmentationImageRed hX).liftQ l hk
  refine ⟨MonoidHom.toAdditiveRight.symm L.toAddMonoidHom, MonoidHom.ext fun x => ?_⟩
  exact DFunLike.congr_fun hχ x

/-- For a central isogeny, every Galois-fixed character of the algebraic fundamental
group lifts to the refined center. -/
theorem centerImageSurjective : CenterImageSurjectiveStatement.{u} := by
  intro F K _ _ _ _ X hX hq
  exact centerImage_surjective_of_injective hX
    (fundamentalGroupMap_injective_of_isCentralIsogeny F K X.G X.Gbar
      hX.reductive hX.reductive_bar X.q hq)

end Langlands.Endoscopy.Rigid
