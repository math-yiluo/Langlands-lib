import Langlands.Representation.Shahidi.RankOneLeviCoefficientGamma
import Langlands.Representation.Shahidi.LeviLocalCoefficientExistenceProof
import Langlands.Representation.GodementJacquet.TateCharacterReduction
import Langlands.Representation.RankinSelberg.SmoothDualPairFactors
import Langlands.Representation.RankinSelberg.UniformRankOneTwistProof
import Langlands.Representation.EquivalencePullback

/-! # The uniform Levi coefficient comparison at ranks one and one -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Shahidi

open GeneralLinear GodementJacquet HarmonicAnalysis LocalFactor.PadicAbelian MeasureTheory
  RankinSelberg Whittaker

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldT2 : T2Space F.Carrier := (T).fieldT2
private local instance fieldNonarchimedean : NonarchimedeanRing F.Carrier := by
  convert! ValuativeRel.nonarchimedeanRing F.Carrier
  exact Valuation.toTopologicalSpace_eq _
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel _
private local instance fieldBorel : BorelSpace F.Carrier := ⟨rfl⟩

local notation "G₁" => GeneralLinear (0 + 1) F.Carrier

/-- At the rank pair `(1, 1)` the self-dual scalar measure works for the
intertwining integral and both Jacquet integrals of every generic pair. -/
def LeviRankOneLocalCoefficientGammaStatement : Prop :=
  ∀ (ψ : UnitaryAdditiveCharacter F.Carrier) (ν : SelfDualHaar T ψ),
    (T).additiveConductor ψ = 0 →
    ∀ {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
      (π₁ : Representation ℂ G₁ V₁) (π₂ : Representation ℂ G₁ V₂),
      IsGeneric ψ 0 π₁ → IsGeneric ψ 0 π₂ →
      ∀ ω₂ : F.Carrierˣ →* ℂˣ, Classification.HasGLCentralCharacter F.Carrier 1 π₂ ω₂ →
      IsLeviLocalCoefficientGammaComparison F ψ ν π₁ π₂ ω₂
        (rectangularMeasure ν.val 1 1) (rectangularMeasure ν.val 1 1) (rectangularMeasure ν.val 1 1)

private theorem scalarCharacter_of_rankOneEquiv
    {V : Type uV} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ G₁ V}
    {χ : Quasicharacter F.Carrier} (e : π.Equiv (rankOneCharacter χ.toMonoidHom)) :
    Classification.HasScalarCharacter π GeneralLinear.scalar χ.toMonoidHom := by
  intro a v
  apply e.toLinearEquiv.injective
  rw [map_smul]
  have he := Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap
    (GeneralLinear.scalar a) v
  change e.toLinearEquiv (π (GeneralLinear.scalar a) v) =
    (χ (determinant (GeneralLinear.scalar a : G₁)) : ℂ) • e.toLinearEquiv v at he
  change e.toLinearEquiv (π (GeneralLinear.scalar a) v) = (χ a : ℂ) • e.toLinearEquiv v
  have hdet : determinant (GeneralLinear.scalar a : G₁) = a :=
    (tateScalarEquiv F.Carrier).left_inv a
  rw [hdet] at he
  exact he

private def rankOneInverseTransposeCharacterEquiv (χ : Quasicharacter F.Carrier) :
    (inverseTransposePullback (rankOneCharacter χ.toMonoidHom)).Equiv
      (rankOneCharacter (χ⁻¹).toMonoidHom) :=
  Representation.Equiv.mk (LinearEquiv.refl ℂ ℂ) fun g => by
    apply LinearMap.ext
    intro v
    change (χ (determinant (inverseTranspose 1 F.Carrier g)) : ℂ) • v =
      (χ⁻¹ (determinant g) : ℂ) • v
    rw [RankOneGammaTwist.determinant_inverseTranspose, map_inv, quasicharacter_inv_coe,
      Units.val_inv_eq_inv_val]

private def rankOneCharacterRatioTwistEquiv (χ₁ χ₂ : Quasicharacter F.Carrier) :
    (Langlands.twist ((χ₂⁻¹).toMonoidHom.comp determinant)
      (rankOneCharacter χ₁.toMonoidHom)).Equiv (rankOneCharacter (χ₁ * χ₂⁻¹).toMonoidHom) :=
  Representation.Equiv.mk (LinearEquiv.refl ℂ ℂ) fun g => by
    apply LinearMap.ext
    intro v
    change (χ₂⁻¹ (determinant g) : ℂ) • ((χ₁ (determinant g) : ℂ) • v) =
      (((χ₁ (determinant g) * χ₂⁻¹ (determinant g) : ℂˣ) : ℂ)) • v
    rw [smul_smul, Units.val_mul, mul_comm]

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 3600 in
/-- The scalar comparison transports to the original admissible
irreducible rank-one representations and the actual smooth dual. -/
theorem leviRankOneLocalCoefficientGamma : LeviRankOneLocalCoefficientGammaStatement.{uF,uV} F := by
  intro ψ ν hψ V₁ V₂ _ _ _ _ π₁ π₂ hπ₁ hπ₂ ω₂ hω₂
  let := (T).generalLinearTopologicalGroup 1
  obtain ⟨χ₁, ⟨e₁⟩⟩ := exists_tateCharacterModel π₁ hπ₁.2.1 hπ₁.1
  obtain ⟨χ₂, ⟨e₂⟩⟩ := exists_tateCharacterModel π₂ hπ₂.2.1 hπ₂.1
  have hs₁ := scalarCharacter_of_rankOneEquiv F e₁
  have hs₂ := scalarCharacter_of_rankOneEquiv F e₂
  have hω : (χ₂.toMonoidHom (-1) : ℂ) = (ω₂ (-1) : ℂ) := by
    let v := e₂.symm 1
    have hv := (hs₂ (-1) v).symm.trans (hω₂ (-1) v)
    have hv' := congrArg e₂.toLinearEquiv hv
    have h₁ : e₂.toLinearEquiv v = 1 := e₂.toLinearEquiv.apply_symm_apply 1
    simpa only [map_smul, smul_eq_mul, h₁, mul_one] using hv'
  let χ := χ₁ * χ₂⁻¹
  have hχact (a : F.Carrierˣ) : χ a = χ₁.toMonoidHom a / χ₂.toMonoidHom a := div_eq_mul_inv _ _ |>.symm
  let πχ := rankOneCharacter χ.toMonoidHom
  let πtriv := rankOneCharacter (1 : F.Carrierˣ →* ℂˣ)
  have hiχ : πχ.IsIrreducible :=
    Classification.isIrreducible_of_linearEquiv_complex πχ (LinearEquiv.refl ℂ ℂ)
  have hχ := Whittaker.isGeneric_rankOne ψ πχ (rankOneCharacter_isOfWhittakerType p F ψ χ).1
  have htriv := UniformRankOneTwist.isGeneric_rankOneCharacter_one F ψ
  let G := genericSymmetricGammaFactor F ψ ν.val ν.property πχ πtriv hχ htriv
  have hG : IsPadicSymmetricGammaFactor F ψ ν.val πχ πtriv G :=
    genericSymmetricGammaFactor_isPadic F ψ ν.val ν.property πχ πtriv hχ htriv
  have hGscalar := isRankOneScalarGammaEquation_of_factor F ψ χ ν.val hG
  have hGtwist := (IsPadicSymmetricGammaFactor.congr_equiv
    (rankOneCharacterRatioTwistEquiv F χ₁ χ₂) (Representation.Equiv.refl πtriv)).mpr hG
  have hGpair := (rankOneGammaTwist p F ψ ν.val 0 (rankOneCharacter χ₁.toMonoidHom)
    (χ₂⁻¹).toMonoidHom G).mp hGtwist
  let eT := Cohomology.HyperextAbutment.equivComp e₂ (inverseTranspose 1 F.Carrier).toMonoidHom
  let eDual : (smoothContragredient π₂).Equiv (rankOneCharacter (χ₂⁻¹).toMonoidHom) :=
    ((inverseTransposeSmoothDualEquiv F π₂ hπ₂.2.1 hπ₂.1).symm.trans eT).trans
      (rankOneInverseTransposeCharacterEquiv F χ₂)
  have hGactual := (IsPadicSymmetricGammaFactor.congr_equiv e₁ eDual).mpr hGpair
  obtain ⟨C, hC⟩ := (T).leviShahidiLocalCoefficientExistence.{uF,uV} 0 0 ψ hψ
    ν.val ν.val ν.val V₁ V₂ π₁ π₂ hπ₁ hπ₂
  have heq := rankOneLeviScalarComparison F π₁ π₂ ψ ν hπ₁.2.1.1 hπ₂.2.1.1
    hs₁ hs₂ χ hχact C G hC hGscalar
  refine ⟨C, G, hC, hGactual, ?_⟩
  rw [pow_one, ← hω]
  exact heq

end Langlands.Shahidi
