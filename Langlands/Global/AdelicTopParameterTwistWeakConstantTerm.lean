import Langlands.Global.AdelicEisensteinFarRegionTerms
import Langlands.Global.AdelicTopEisensteinContinuation
import Langlands.Global.AdelicIntertwiningInvertedRootReduction

/-! # Weak constant terms commute with a unitary full-group twist -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] (fam : StandardParabolicFamily F G)
  (Q : StandardIndex F G fam.i fam.ν) {K : Subgroup (AdelicGroupPoints F G)}
  (hK : IsIwasawaCompact (fam.p fam.top) K)
  {d N : ℕ} (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)

local notation "A" => AdelicGroupPoints F G
local notation "P" => fam.P fam.top
local notation "J" => fam.P Q
local notation "Γ" => parabolicQuotientSubgroup F (fam.p Q) (fam.iU Q) (fam.l Q)
local notation "Kinf" => K.comap (ofInfinite F G).toMonoidHom
local notation "hc" => adelicDifferentialCommutator_of_smooth F G hsmooth

local instance : IsIso (fam.p fam.top) := fam.isIso_topParabolic
local instance : IsClosedImmersion (fam.p fam.top).hom.hom.left := fam.isClosedImmersion_p fam.top

private theorem topHeightPower_parabolicQuotient_mul (lam : ComplexCharacterParameter F P)
    (z : A) (hz : z ∈ Γ) (g : A) : hK.heightPower lam (z * g) = hK.heightPower lam g := by
  have hnorm : Γ ≤ normOneSubgroup F G := by
    apply sup_le
    · rintro _ ⟨u, rfl⟩
      apply (characterLog_eq_zero_iff F G _).mp
      change characterLog F G (map F (fam.U Q) G (fam.iU Q ≫ fam.p Q) u) = 0
      rw [characterLog_map, characterLog_eq_zero_of_isUnipotent ((fam.isUnipotentRadical Q).1.isUnipotent),
        map_zero]
    · rintro _ ⟨r, rfl⟩
      apply (characterLog_eq_zero_iff F G _).mp
      change characterLog F G (map F (fam.M Q) G (fam.l Q ≫ fam.p Q)
        (rational F (fam.M Q) r)) = 0
      rw [map_rational_eq_rational, characterLog_rational]
  rw [hK.heightPower_mul_of_isIso, hK.heightPower_eq_parameterPower_of_isIso lam z,
    InducedInnerProductIntegrable.parameterPower_of_characterLog_eq_zero _
      ((characterLog_eq_zero_iff F G _).mpr (hnorm hz)), one_mul]

set_option maxHeartbeats 1600000 in
private theorem topParameterTwist_automorphic (hMax : IsMaximalCompactSubgroup F G K)
    (hrho : IsClosedSubgroup rho) {f : A → ℂ} (hf : fam.IsAutomorphicOn hsmooth Kinf rho Q f)
    (lam : ComplexCharacterParameter F P) :
    fam.IsAutomorphicOn hsmooth Kinf rho Q (hK.parameterTwist f lam) := by
  rcases hf with ⟨hInv, hSmooth, hFinite, hCenter, hGrowth⟩
  refine ⟨fun z hz g => ?_, hK.isAdelicSmoothFunction_parameterTwist hMax hsmooth hSmooth lam,
    hK.isInfiniteSubgroupFiniteFunction_parameterTwist hFinite lam,
    hK.isCenterFiniteFunction_parameterTwist_of_isIso hsmooth hc hMax hSmooth hCenter lam,
    hK.hasModerateGrowthFunction_parameterTwist rho hrho hGrowth lam⟩
  rw [IsIwasawaCompact.parameterTwist, IsIwasawaCompact.parameterTwist, hInv _ hz,
    fam.topHeightPower_parabolicQuotient_mul Q hK lam z hz g]

/-- Multiplication by an imaginary full-group character commutes with the actual weak
constant term along every standard parabolic. -/
def TopParameterTwistWeakConstantTermStatement : Prop :=
  IsMaximalCompactSubgroup F G K → IsClosedSubgroup rho →
  ∀ (lam : ComplexCharacterParameter F P), parameterRealPart F P lam = 0 →
    ∀ {f g : A → ℂ}, fam.IsWeakConstantTerm hsmooth Kinf rho Q f g →
      fam.IsWeakConstantTerm hsmooth Kinf rho Q (hK.parameterTwist f lam) (hK.parameterTwist g lam)

set_option maxHeartbeats 3000000 in
theorem topParameterTwistWeakConstantTerm : fam.TopParameterTwistWeakConstantTermStatement Q hK rho hsmooth := by
  classical
  intro hMax hrho lam hlam f g hg
  obtain ⟨s, c, hC, hsum⟩ := hg
  let θ := parameterRestrict (fam.nestedParabolicHom (fam.le_top Q)) lam
  let e := Equiv.addRight θ
  let v (l : ComplexCharacterParameter F J) := hK.parameterTwist (c (e.symm l)) lam
  have hT (l : ComplexCharacterParameter F J) : v (e l) = hK.parameterTwist (c l) lam := by
    dsimp only [v]
    rw [e.symm_apply_apply]
  have hθ : parameterRealPart F J θ = 0 := by
    rw [show θ = parameterRestrict (fam.nestedParabolicHom (fam.le_top Q)) lam from rfl,
      parameterRealPart_parameterRestrict, hlam, map_zero]
  have hReal (l : ComplexCharacterParameter F J) :
      parameterRealPart F J (e l) = parameterRealPart F J l := by
    change parameterRealPart F J (l + θ) = _
    rw [map_add, hθ, add_zero]
  let L : (A → ℂ) →ₗ[ℂ] (A → ℂ) := LinearMap.mulRight ℂ (hK.heightPower lam)
  have hsumT (t : Finset (ComplexCharacterParameter F J)) :
      ∑ l ∈ t.map e.toEmbedding, v l = L (∑ l ∈ t, c l) := by
    rw [Finset.sum_map, map_sum]
    exact Finset.sum_congr rfl fun l _ => hT l
  refine ⟨s.map e.toEmbedding, v, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [fam.constantTerm_parameterTwist fam.top Q hK (fam.le_top Q), hsumT, ← hC.sum_eq]
    rfl
  · intro l hl
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hl
    change fam.IsAutomorphicOn hsmooth Kinf rho Q (v (e u))
    rw [hT]
    exact fam.topParameterTwist_automorphic Q hK rho hsmooth hMax hrho (hC.automorphic u hu) lam
  · intro l hl
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hl
    change fam.HasExponent Q (u + θ) (v (e u))
    rw [hT]
    apply (fam.hasExponent_iff Q _ _).mpr
    rw [add_right_comm]
    exact fam.hasUnnormalizedExponent_parameterTwist_of_le (fam.le_top Q) hK lam
      ((fam.hasExponent_iff Q _ _).mp (hC.exponent u hu))
  · let p (l : ComplexCharacterParameter F J) := parameterRealPart F J l = 0
    have hFilter : (s.map e.toEmbedding).filter p = (s.filter p).map e.toEmbedding := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨⟨u, hu, rfl⟩, he⟩
        exact ⟨u, ⟨hu, (hReal u).symm.trans he⟩, rfl⟩
      · rintro ⟨u, ⟨hu, he⟩, rfl⟩
        exact ⟨⟨u, hu, rfl⟩, (hReal u).trans he⟩
    change L g = ∑ l ∈ (s.map e.toEmbedding).filter p, v l
    rw [hFilter, hsumT, hsum]
    rfl

end Langlands.Global.StandardParabolicFamily
