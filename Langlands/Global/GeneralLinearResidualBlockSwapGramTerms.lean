import Langlands.Global.GeneralLinearResidualBlockSwapGramPairing
import Langlands.Global.GeneralLinearResidualBlockSwapContourKernel
import Langlands.Global.AdelicIntertwiningIdentity
import Langlands.Global.AdelicIntertwiningImaginaryUnitarityReduction

/-! # The two-block Gram terms

The block-swap term has a real target coroot direction. On the initial
contour its Gram integrand is the conjugate of the corresponding entire
height weight times the ordinary Levi pairing. When the blocks have equal
size, every lift of the identity class gives back the source section.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj TensorProduct ComplexConjugate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000

namespace Langlands.Global.GeneralLinearResidual

open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Analysis
open CuspidalPairEisenstein AdelicBlockEisensteinGeometry
open GeneralLinearStandardFamily (family blockIndex isIwasawaCompact_p isIwasawaCompact_p_blockIndex
  relativeBlockParameter)

variable (F : Type) [Field F] [NumberField F] (r t : ℕ)

local notation "N" => (r + t + 2)
local notation "B" => blockShape r t
local notation "C" => blockSwapTargetShape r t
local notation "𝕜" => CommRingCat.of F
local notation "G" => groupScheme (Fin N) 𝕜
local notation "A" => AdelicGroupPoints F G
local notation "fam" => family F N
local notation "I" => blockIndex F N B
local notation "J" => blockIndex F N C
local notation "P" => StandardParabolicFamily.P (family F N) I
local notation "Q" => StandardParabolicFamily.P (family F N) J

private local instance : IsAffine (G).X.left := isAffine_groupScheme (Fin N) 𝕜
private local instance : IsAffineHom (G).X.hom := isAffineHom_groupScheme (n := Fin N) (R := 𝕜)
private local instance : Smooth (G).X.hom := smoothStatement (Fin N) 𝕜
private local instance : LocallyOfFiniteType (G).X.hom := inferInstance
private local instance : Mono (fam).i.hom.hom.left := (fam).maximalSplit.isSplitSubtorus.mono

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

omit [NumberField F] in
private theorem weylParameter_realToComplex (c : (fam).M J ⟶ (fam).M I)
    (ret : Q ⟶ (fam).M J) (param : RealCharacterParameter F P) :
    weylParameter ((fam).l I) c ret (realToComplexParameter P param) =
      realToComplexParameter Q (realWeylParameter ((fam).l I) c ret param) := by
  induction param using TensorProduct.inductionOn with
  | tmul s χ => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The real target coroot values of the transported two-block line direction. -/
def blockSwapWeylDirection (c : (fam).M J ⟶ (fam).M I) (ret : Q ⟶ (fam).M J)
    (α : (fam).relativeSimpleRoots J) : ℝ :=
  realParameterPairing F Q
    (realWeylParameter ((fam).l I) c ret (relativeBlockParameter F B (firstBlock r t)))
    ((fam).relativeCoroot J α)

omit [NumberField F] in
theorem complexParameterPairing_blockSwapLine (c : (fam).M J ⟶ (fam).M I)
    (ret : Q ⟶ (fam).M J) (α : (fam).relativeSimpleRoots J) (z : ℂ) :
    complexParameterPairing F Q
      (weylParameter ((fam).l I) c ret (z • blockSwapLineFamilyParameter F r t))
      ((fam).relativeCoroot J α) = z * (blockSwapWeylDirection F r t c ret α : ℂ) := by
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul,
    ← realToComplexParameter_relativeBlockParameter_firstBlock F r t,
    weylParameter_realToComplex, complexParameterPairing_realToComplex]
  rfl

set_option maxHeartbeats 1500000 in
/-- The normalized intertwining operator of an identity Weyl lift preserves
every invariant section when the block sizes coincide. -/
theorem blockSwapIdentityIntertwiningOperator_eq (hrt : r = t)
    (n : normalizerPoints (fam).i)
    (hn : (QuotientGroup.mk n : relativeWeylGroup (fam).i) = 1)
    (c : (fam).M J ⟶ (fam).M I) (ret : Q ⟶ (fam).M J)
    (hw : IsWeylConjugation ((fam).p I) ((fam).l I) ((fam).p J) ((fam).l J) n.val c)
    (hret : (fam).l J ≫ ret = 𝟙 ((fam).M J))
    (φ : A → ℂ) (hφ : IsLeftInvariantUnder F G
      (parabolicQuotientSubgroup F ((fam).p I) ((fam).iU I) ((fam).l I)) φ)
    (param : ComplexCharacterParameter F P) :
    (isIwasawaCompact_p_blockIndex F N B).intertwiningOperator
      (isIwasawaCompact_p_blockIndex F N C) ((fam).iU I) ((fam).l I) ((fam).iU J)
      c ret n.val φ param = φ := by
  have hIJ : I = J :=
    congrArg (blockIndex F N) (blockSwapTargetShape_eq_source_of_eq r t hrt).symm
  have hcent : n.val ∈ centralizerPoints (fam).i :=
    Subgroup.mem_subgroupOf.mp ((QuotientGroup.eq_one_iff n).mp hn)
  have hlevi : n.val ∈ standardLeviPoints (fam).i (fam).ν (I).val :=
    centralizerPoints_le_standardLeviPoints (fam).i (fam).ν (I).val hcent
  obtain ⟨m, hm⟩ := ((fam).mem_standardLeviPoints_iff I _).mp hlevi
  have hn_eq : n.val = 1 * (m ≫ ((fam).l I ≫ (fam).p I).hom.hom) := by
    rw [← hm, one_mul]
  have hw₀ : IsWeylConjugation ((fam).p I) ((fam).l I) ((fam).p I) ((fam).l I) 1
      (𝟙 ((fam).M I)) := by
    refine ⟨inferInstance, ?_⟩
    rw [Category.id_comp, ← (G).innerIso_inv_hom, inv_one, (G).innerIso_one_hom,
      Category.comp_id]
  obtain ⟨_, _, proj, -, -, hproj, -⟩ := ((fam).isCompatible I).levi.exists_unipotentRadical_retraction
  funext g
  rw [← (fam).intertwiningOperator_eq_of_eq_mul_levi (isIwasawaCompact_p F N)
    hIJ hw₀ hw hproj hret m hn_eq φ hφ param g]
  exact (isIwasawaCompact_p_blockIndex F N B).intertwiningOperator_one_self
    ((fam).iU I) ((fam).rootPresentation I) proj hproj ((fam).isUnipotentRadical I) φ
    (fun x hx => hφ x (Subgroup.mem_sup_left hx)) param g

set_option maxHeartbeats 1700000 in
/-- The block-swap integrand in the compact-height Gram identity is the
conjugate of the scalar pairing times its entire height weight. -/
theorem blockSwapGramIntegrand_eq_contourWeight
    (n : normalizerPoints (fam).i)
    (hn : (QuotientGroup.mk n : relativeWeylGroup (fam).i) = (blockSwapMatchingWeylIndex F r t).val)
    (c : (fam).M J ⟶ (fam).M I) (ret : Q ⟶ (fam).M J)
    (hw : IsWeylConjugation ((fam).p I) ((fam).l I) ((fam).p J) ((fam).l J) n.val c)
    (hret : (fam).l J ≫ ret = 𝟙 ((fam).M J))
    (φ : AdelicGL F N → ℂ) (hφ : IsLeftInvariantUnder F G
      (parabolicQuotientSubgroup F ((fam).p I) ((fam).iU I) ((fam).l I))
      (blockSwapSchemeSection F r t φ))
    (test : A → ℂ) (k : A) (σ x : Fin 1 → ℝ)
    {m : ℕ} (roots : Fin m ≃ (fam).relativeSimpleRoots J)
    (source : EuclideanSpace ℝ (Fin 1) → ℂ) (target : EuclideanSpace ℝ (Fin m) → ℂ) :
    let param := realToComplexParameter P (blockSwapLineCoordinates F r t σ) +
      imaginaryParameter F P (((2 * Real.pi) • blockSwapLineCoordinates F r t) x)
    let op := (isIwasawaCompact_p_blockIndex F N B).intertwiningOperator
      (isIwasawaCompact_p_blockIndex F N C) ((fam).iU I) ((fam).l I) ((fam).iU J)
      c ret n.val (blockSwapSchemeSection F r t φ) param
    let z := (σ 0 : ℂ) + ((2 * Real.pi * x 0 : ℝ) : ℂ) * Complex.I
    conj (compactHeightSpectralCoefficient source σ x) *
        (compactHeightLaplace target (fun j => -conj (complexParameterPairing F Q
          (weylParameter ((fam).l I) c ret param) ((fam).relativeCoroot J (roots j)))) *
          conj ((fam).inducingLeviPairingAt J op test k)) =
      conj (blockSwapContourWeight source target (fun j => (blockSwapWeylDirection F r t
        c ret (roots j) : ℂ)) z * blockSwapLeviPairingOnLine F r t φ test k z) := by
  dsimp only
  rw [blockSwapLeviPairingOnLine_eq_family F r t n hn c ret hw hret φ hφ,
    blockSwapLineCoordinates_vertical F r t]
  simp only [complexParameterPairing_blockSwapLine F r t c ret]
  rw [blockSwapContourWeight_eq_conj_coefficients source target _ σ x, map_mul,
    Complex.conj_conj]
  simp only [mul_assoc]

end Langlands.Global.GeneralLinearResidual
