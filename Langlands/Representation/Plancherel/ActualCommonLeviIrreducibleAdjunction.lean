import Langlands.Representation.Plancherel.ActualCommonLeviV3UnitAdjunction

/-! # Exact adjunction of the actual common-Levi integrals at irreducible parameters -/

noncomputable section

set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
set_option quotPrecheck false

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open scoped CategoryTheory.MonObj NNReal
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Plancherel.ActualCommonLeviV3

open Aubert.General Induction StandardIntertwining CompactInduction
open DynamicOppositeStandardIntertwining DynamicCommonLeviComposition DynamicCommonLeviCompact
open DynamicCommonLeviContinuation ActualCommonLeviTensor ActualCommonLeviCompactTensor
open ActualCommonLeviIwasawa

attribute [local instance]
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningT2Space
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsTopologicalGroup
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningT2Space2
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningLocallyCompactSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningNonarchimedeanGroup
  DynamicOppositeStandardIntertwining.centralizerClosedImmersion
  DynamicOppositeStandardIntertwining.centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicCommonLeviContinuation.radicalMeasurable
  DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable
  DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable
  DynamicCommonLeviContinuation.quotientBorel
  ambientMeasurable ambientBorel leviMeasurable leviBorel
  leviLocallyCompact parabolicLocallyCompact

open private compactPictureDualPairing_dualInductionEquiv
  from Langlands.Representation.Plancherel.ActualCommonLeviV3UnitAdjunction
open private compactFamily_forwardTest_eq compactFamily_reverseTest_eq
  from Langlands.Representation.Plancherel.ActualCommonLeviContinuedTests

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (A : SmoothRep.{0, u, uV} ℂ (levi χ))
  (K : OpenSubgroup (RationalPoint F G.X))
  (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (hψ : Dynamic.centralizer ψ = Dynamic.centralizer χ)
  (ψ' : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (hψ' : Dynamic.centralizer ψ' = Dynamic.centralizer χ)

local notation "Γ" => RationalPoint F G.X
local notation "h₀" => commonDecomposition χ ψ hψ
local notation "h₁" => commonDecomposition χ ψ' hψ'
local notation "hU₀" => radical_isClosed ψ
local notation "hU₁" => radical_isClosed ψ'
local notation "hP₀" => DynamicOppositeCanonicalScalar.parabolic_isClosed ψ
local notation "hP₁" => DynamicOppositeCanonicalScalar.parabolic_isClosed ψ'
local notation "hr₀" => commonProjection_continuous χ ψ hψ
local notation "hr₁" => commonProjection_continuous χ ψ' hψ'
local notation "Z" => unramifiedCharacters (normCharacters χ)
local notation "hUnimod[" ψ "," g "]" => DynamicOppositeCanonicalScalar.radical_unimodular ψ g
local notation "Norm[" h "," hU "," w "]" => (normalizedInductionFunctor h hU).obj (twistObject χ w A)
local notation "Dual[" h "," hU "," w "]" =>
  (DynamicNormalization.leviTwistedInductionFunctor h hU).obj (twistObject χ w A).contragredient

/-- The reverse actual integral on the smooth contragredient at the inverse parameter, read
between the two positive-Levi inductions of the smooth dual of the twist. -/
def actualReverseDual (hG : IsConnectedReductive G) (hK : IsCompact (K : Set Γ))
    (hδ' : SquaredModulusCompatibility h₁ hU₁ h₀ hU₀) (z : Z)
    (hz' : z⁻¹ ∈ pairFullDomainRegion χ K hK ψ' hψ' ψ A.contragredient) :
    (Dual[h₁, hU₁, z]).representation.IntertwiningMap (Dual[h₀, hU₀, z]).representation :=
  ((dualInductionEquiv χ hG ψ hψ A z).symm.toIntertwiningMap.comp
    (pairFamily χ K hK ψ' hψ' ψ hψ hδ' A.contragredient ⟨z⁻¹, hz'⟩)).comp
      (dualInductionEquiv χ hG ψ' hψ' A z).toIntertwiningMap

/-- The compact restriction of the reverse actual integral is the compact family of the reverse
pair on the smooth contragredient. -/
theorem actualReverseDual_compact (hG : IsConnectedReductive G) (hK : IsCompact (K : Set Γ))
    (hψK : ∀ g : Γ, ∃ p : parabolic ψ, ∃ k : K, g = (p : Γ) * (k : Γ))
    (hψ'K : ∀ g : Γ, ∃ p : parabolic ψ', ∃ k : K, g = (p : Γ) * (k : Γ))
    (hδ' : SquaredModulusCompatibility h₁ hU₁ h₀ hU₀) (z : Z)
    (hz' : z⁻¹ ∈ pairFullDomainRegion χ K hK ψ' hψ' ψ A.contragredient)
    (ℓ : Dual[h₁, hU₁, z]) :
    dualCompactEquiv χ hG K hK ψ hψ hψK A z (actualReverseDual χ A K ψ hψ ψ' hψ' hG hK hδ' z hz' ℓ) =
      compactFamily χ hG K hK ψ' hψ' hψ'K ψ hψ hψK hδ' A.contragredient ⟨z⁻¹, hz'⟩
        (dualCompactEquiv χ hG K hK ψ' hψ' hψ'K A z ℓ) := by
  change compactEquiv χ hG K hK ψ hψ hψK z⁻¹ A.contragredient
    ((dualInductionEquiv χ hG ψ hψ A z)
      ((dualInductionEquiv χ hG ψ hψ A z).symm
        (pairFamily χ K hK ψ' hψ' ψ hψ hδ' A.contragredient ⟨z⁻¹, hz'⟩
          (dualInductionEquiv χ hG ψ' hψ' A z ℓ)))) = _
  rw [Representation.Equiv.apply_symm_apply]
  change _ = compactEquiv χ hG K hK ψ hψ hψK z⁻¹ A.contragredient
    (pairFamily χ K hK ψ' hψ' ψ hψ hδ' A.contragredient ⟨z⁻¹, hz'⟩
      ((compactEquiv χ hG K hK ψ' hψ' hψ'K z⁻¹ A.contragredient).symm
        (compactEquiv χ hG K hK ψ' hψ' hψ'K z⁻¹ A.contragredient
          (dualInductionEquiv χ hG ψ' hψ' A z ℓ))))
  rw [LinearEquiv.symm_apply_apply]

local notation "Iw[" P "]" => ∀ g : Γ, ∃ p : P, ∃ k : K, g = (p : Γ) * (k : Γ)

set_option maxHeartbeats 4000000 in
/-- At a parameter where both actual integrals converge and both normalized inductions are
irreducible, the actual integral from `P_G(ψ)` to `P_G(ψ')` at `z` and the reverse actual
integral on the smooth contragredient at `z⁻¹` are exactly adjoint for the compact pairing. -/
theorem compactFamily_adjunction_of_irreducible [Nontrivial A]
    (hG : IsConnectedReductive G) (hK : IsCompact (K : Set Γ))
    (hψK : Iw[parabolic ψ]) (hψ'K : Iw[parabolic ψ'])
    (hδ : SquaredModulusCompatibility h₀ hU₀ h₁ hU₁)
    (hδ' : SquaredModulusCompatibility h₁ hU₁ h₀ hU₀)
    (z : pairFullDomainRegion χ K hK ψ hψ ψ' A)
    (hz' : z.val⁻¹ ∈ pairFullDomainRegion χ K hK ψ' hψ' ψ A.contragredient)
    (hA : (twistObject χ z.val A).IsAdmissible)
    (hi₀ : (Norm[h₀, hU₀, z.val]).IsIrreducible) (hi₁ : (Norm[h₁, hU₁, z.val]).IsIrreducible)
    (s₀ : CompactInductionPicture h₀ K A) (s₁ : CompactInductionPicture h₁ K A.contragredient) :
    compactPictureDualPairing h₁ K hK A
        (compactFamily χ hG K hK ψ hψ hψK ψ' hψ' hψ'K hδ A z s₀) s₁ =
      compactPictureDualPairing h₀ K hK A s₀
        (compactFamily χ hG K hK ψ' hψ' hψ'K ψ hψ hψK hδ' A.contragredient ⟨z.val⁻¹, hz'⟩ s₁) := by
  let B := twistObject χ z.val A
  let a₀ := normalizedInductionLeviEquiv h₀ hU₀ hUnimod[ψ, hG] B
  let a₁ := normalizedInductionLeviEquiv h₁ hU₁ hUnimod[ψ', hG] B
  let d₀ := leviInducedSmoothDualEquiv h₀ hU₀ B K hUnimod[ψ, hG] hK hP₀ hr₀
    (iwasawa_sets K ψ hψK) (ambient_modularCharacter hG) (common_modularCharacter χ hG ψ hψ) hA
  let d₁ := leviInducedSmoothDualEquiv h₁ hU₁ B K hUnimod[ψ', hG] hK hP₁ hr₁
    (iwasawa_sets K ψ' hψ'K) (ambient_modularCharacter hG) (common_modularCharacter χ hG ψ' hψ') hA
  let J := pairFamily χ K hK ψ hψ ψ' hψ' hδ A z
  let T : (Norm[h₀, hU₀, z.val]).representation.IntertwiningMap
      (Norm[h₁, hU₁, z.val]).representation :=
    (a₁.symm.toIntertwiningMap.comp J).comp a₀.toIntertwiningMap
  let R := actualReverseDual χ A K ψ hψ ψ' hψ' hG hK hδ' z.val hz'
  let c₀ := compactEquiv χ hG K hK ψ hψ hψK z.val A
  let c₁ := compactEquiv χ hG K hK ψ' hψ' hψ'K z.val A
  let cd₁ := dualCompactEquiv χ hG K hK ψ' hψ' hψ'K A z.val
  have hfwd (x : (DynamicNormalization.leviTwistedInductionFunctor h₀ hU₀).obj B)
      (ℓ : Dual[h₁, hU₁, z.val]) :
      compactPictureDualPairing h₁ K hK A
          (compactFamily χ hG K hK ψ hψ hψK ψ' hψ' hψ'K hδ A z (c₀ x)) (cd₁ ℓ) =
        smoothDualPairing (Norm[h₁, hU₁, z.val]).representation (d₁ ℓ) (T (a₀.symm x)) := by
    change compactPictureDualPairing h₁ K hK A (c₁ (J (c₀.symm (c₀ x)))) (cd₁ ℓ) =
      smoothDualPairing (Norm[h₁, hU₁, z.val]).representation (d₁ ℓ) (a₁.symm (J (a₀ (a₀.symm x))))
    rw [LinearEquiv.symm_apply_apply, Representation.Equiv.apply_symm_apply]
    exact (compactPictureDualPairing_dualInductionEquiv χ A K ψ' hψ' hG hK hψ'K
      z.val hA (J x) ℓ).symm
  have hrev (x : (DynamicNormalization.leviTwistedInductionFunctor h₀ hU₀).obj B)
      (ℓ : Dual[h₁, hU₁, z.val]) :
      compactPictureDualPairing h₀ K hK A (c₀ x)
          (compactFamily χ hG K hK ψ' hψ' hψ'K ψ hψ hψK hδ' A.contragredient ⟨z.val⁻¹, hz'⟩
            (cd₁ ℓ)) =
        smoothDualPairing (Norm[h₀, hU₀, z.val]).representation (d₀ (R ℓ)) (a₀.symm x) := by
    rw [← actualReverseDual_compact χ A K ψ hψ ψ' hψ' hG hK hψK hψ'K hδ' z.val hz' ℓ]
    exact (compactPictureDualPairing_dualInductionEquiv χ A K ψ hψ hG hK hψK
      z.val hA x (R ℓ)).symm
  let t := chooseCompactAdjunctionTest χ K ψ hψ ψ' hψ' A hG
  let C := compactAdjunctionTestValue χ K hK ψ hψ ψ' hψ' A t
  have hC : C ≠ 0 := compactAdjunctionTestValue_ne_zero χ K hK ψ hψ ψ' hψ' A t
  let x₀ := c₀.symm (sourceAdjunctionCompactTest χ K ψ hψ ψ' hψ' A t hG hK hψK)
  let ℓ₀ := cd₁.symm (targetAdjunctionCompactTest χ K ψ hψ ψ' hψ' A t hG hK hψ'K)
  have hT₀ : smoothDualPairing (Norm[h₁, hU₁, z.val]).representation (d₁ ℓ₀) (T (a₀.symm x₀)) =
      C := by
    rw [← hfwd, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact compactFamily_forwardTest_eq χ K ψ hψ ψ' hψ' A t hG hK hψK hψ'K hδ z
  have hS₀ : smoothDualPairing (Norm[h₀, hU₀, z.val]).representation (d₀ (R ℓ₀)) (a₀.symm x₀) =
      C := by
    rw [← hrev, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact compactFamily_reverseTest_eq χ K ψ hψ ψ' hψ' A t hG hK hψK hψ'K hδ hδ' z.val hz'
  have hT : T ≠ 0 := by
    intro h
    apply hC
    rw [← hT₀, h]
    exact (congrArg (smoothDualPairing (Norm[h₁, hU₁, z.val]).representation (d₁ ℓ₀))
      (map_zero ((0 : (Norm[h₀, hU₀, z.val]).representation.IntertwiningMap
        (Norm[h₁, hU₁, z.val]).representation)))).trans (map_zero _)
  let := hi₀
  let := hi₁
  let e := T.ofBijective ((Representation.IsIrreducible.bijective_or_eq_zero T).resolve_right hT)
  have ha := induced_isAdmissible h₁ hU₁ K hK (iwasawa_sets K ψ' hψ'K) B hr₁ hA
  have hdual := (SmoothRep.isIrreducible_contragredient_iff
    (compactOpenCofinal_of_nonarchimedean Γ) (Norm[h₁, hU₁, z.val]) ha).mpr hi₁
  let forwardDual := smoothContragredientEquiv e
  let Φ := (d₀.toIntertwiningMap.comp R).comp d₁.symm.toIntertwiningMap
  obtain ⟨r, hr, _⟩ := Schur.separableSmooth_scalarEndomorphism
    (Norm[h₁, hU₁, z.val]).contragredient.representation
    (Norm[h₁, hU₁, z.val]).contragredient.isSmooth hdual
    (forwardDual.symm.toIntertwiningMap.comp Φ)
  have hscale (m : (Norm[h₁, hU₁, z.val]).contragredient) : Φ m = r • forwardDual m := by
    have h := congrArg (fun S : (Norm[h₁, hU₁, z.val]).contragredient.representation.IntertwiningMap
      (Norm[h₁, hU₁, z.val]).contragredient.representation => forwardDual (S m)) hr
    exact ((forwardDual.apply_symm_apply (Φ m)).symm.trans h).trans (map_smul forwardDual r m)
  have hpair (f : Norm[h₀, hU₀, z.val]) (ℓ : Dual[h₁, hU₁, z.val]) :
      smoothDualPairing (Norm[h₀, hU₀, z.val]).representation (d₀ (R ℓ)) f =
        r * smoothDualPairing (Norm[h₁, hU₁, z.val]).representation (d₁ ℓ) (T f) := by
    have hm : d₀ (R ℓ) = Φ (d₁ ℓ) := congrArg (fun m => d₀ (R m)) (d₁.symm_apply_apply ℓ).symm
    rw [hm, hscale]
    rfl
  have hr1 : r = 1 := by
    have h := hpair (a₀.symm x₀) ℓ₀
    rw [hS₀, hT₀] at h
    exact (mul_eq_right₀ hC).mp h.symm
  obtain ⟨x, rfl⟩ := c₀.surjective s₀
  obtain ⟨ℓ, rfl⟩ := cd₁.surjective s₁
  rw [hfwd, hrev, hpair, hr1, one_mul]

end Langlands.Plancherel.ActualCommonLeviV3
