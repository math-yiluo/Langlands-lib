import Langlands.Correspondence.Laumon.WeilRealizationLifting
import Langlands.Correspondence.Laumon.WeilRealizationPullback
import WeilConjectures.WeilSheaf.TateTwistPullback

/-!
# Reduction of arithmetic Fourier inversion to the Weil inversion formula

This module proves that `ArithmeticFourierInversionStatement` follows from the comparison
`ArithmeticFourierWeilComparisonStatement` of the arithmetic and Weil Fourier transforms, full
faithfulness of Weil realization (`WeilRealizationFullyFaithfulStatement`) and the compatibility
of Weil realization with Tate twists (`WeilRealizationTateTwistStatement`). The inversion
formula for the Weil transform is weil-conjectures'
`AlgebraicGeometry.nonempty_iso_fourierTransform_comp_self`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

-- Use the instances with which the arithmetic Fourier transform was defined.
attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

/-- For a functor `u` commuting with shifts, the isomorphism `u ≅ [-2] ⋙ u ⋙ [1] ⋙ [1]` given by
`[-2] ⋙ u ≅ u ⋙ [-2]`, `[2] ≅ [1] ⋙ [1]` and `[-2] ⋙ [2] ≅ 𝟭`. -/
def shiftConjugationIso {C D : Type*} [Category C] [Category D] [HasShift C ℤ] [HasShift D ℤ]
    (u : C ⥤ D) [u.CommShift ℤ] :
    u ≅ shiftFunctor C (-2 : ℤ) ⋙ u ⋙ shiftFunctor D (1 : ℤ) ⋙ shiftFunctor D (1 : ℤ) :=
  (Functor.rightUnitor u).symm ≪≫
    Functor.isoWhiskerLeft u (shiftFunctorCompIsoId D (-2 : ℤ) 2 (by norm_num)).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (u.commShiftIso (-2 : ℤ)).symm _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (shiftFunctor C (-2 : ℤ))
      (Functor.isoWhiskerLeft u (shiftFunctorAdd' D (1 : ℤ) 1 2 (by norm_num)))

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

/-- The comparison of the reflection-and-twist functor `K ↦ a^* K ⊗ ℚ̄_ℓ(-1)`, with
`a(x) = -x`, under Weil realization with `weilInversionTarget k ℓ`, built from a comparison `t`
of the arithmetic and Weil Tate twists `(-1)`: realization commutes with `a^*`
(`finiteBaseNativeDescentUpperStarNatIso`), the Weil Tate twist commutes with `a^*`
(`WeilComplex.tateTwistCompUpperStarIso`), and `a^* ≅ [-2] ⋙ a^* ⋙ [1] ⋙ [1]`
(`shiftConjugationIso`). -/
def reflectionTwistRealizationIso
    (t : tensorRight (boundedConstructibleTateTwist ℓ (fourierLine k) (-1) 0) ⋙
        weilRealization k ℓ (fourierLine k) ≅
      weilRealization k ℓ (fourierLine k) ⋙ WeilComplex.tateTwist k ℓ (affineLine k) (-1)) :
    (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ (fourierNegation k) ⋙
        tensorRight (boundedConstructibleTateTwist ℓ (fourierLine k) (-1) 0)) ⋙
        weilRealization k ℓ (fourierLine k) ≅
      weilRealization k ℓ (fourierLine k) ⋙ weilInversionTarget k ℓ :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ t ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (finiteBaseNativeDescentUpperStarNatIso (k₀ := k) (l := ℓ) (affineLine.neg k)).symm _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _
      ((WeilComplex.tateTwistCompUpperStarIso (k₀ := k) (l := ℓ) (affineLine.neg k) (-1)).symm ≪≫
        Functor.isoWhiskerLeft _ (shiftConjugationIso _))

/-- **Reduction of arithmetic Fourier inversion.** The comparison of the arithmetic and Weil
Fourier transforms, full faithfulness of Weil realization and its compatibility with Tate twists
imply `ArithmeticFourierInversionStatement`. -/
def ArithmeticFourierInversionReduction : Prop :=
  ArithmeticFourierWeilComparisonStatement.{u} → WeilRealizationFullyFaithfulStatement.{u} →
    WeilRealizationTateTwistStatement.{u} → ArithmeticFourierInversionStatement.{u}

theorem arithmeticFourierInversionReduction : ArithmeticFourierInversionReduction.{u} := by
  intro hW hFF hT k _ _ ℓ _ _ ψ hψ R F G T T'
  obtain ⟨t⟩ := hT k ℓ (fourierLine k) (-1)
  obtain ⟨_, _⟩ := hFF k ℓ (fourierLine k)
  let hR : R.FullyFaithful := .ofFullyFaithful _
  let hRw := hR.whiskeringRight
    (Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
  let ρ : T ⋙ R ≅ R ⋙ T' := reflectionTwistRealizationIso k ℓ t
  have lift : ∀ (e : F ⋙ R ≅ R ⋙ G) (β : G ⋙ G ≅ T'), ∃ α : F ⋙ F ≅ T,
      Functor.isoWhiskerRight α R ≪≫ ρ = commIsoTwice e ≪≫ Functor.isoWhiskerLeft R β := by
    intro e β
    refine ⟨hRw.preimageIso ((commIsoTwice e ≪≫ Functor.isoWhiskerLeft R β) ≪≫ ρ.symm), ?_⟩
    ext1
    have h : (Functor.isoWhiskerRight
        (hRw.preimageIso ((commIsoTwice e ≪≫ Functor.isoWhiskerLeft R β) ≪≫ ρ.symm)) R).hom =
        ((commIsoTwice e ≪≫ Functor.isoWhiskerLeft R β) ≪≫ ρ.symm).hom :=
      hRw.map_preimage _
    rw [Iso.trans_hom, h]
    simp
  obtain ⟨β₀⟩ := nonempty_iso_fourierTransform_comp_self (l := ℓ) ψ hψ
  obtain ⟨e₀, -⟩ := hW k ℓ ψ
  obtain ⟨α₀, -⟩ := lift e₀ β₀
  exact ⟨⟨α₀⟩, ρ, lift⟩

end Langlands.Henniart.Laumon
