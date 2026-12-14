import Langlands.Global.GeneralLinearResidualBlockSwapSourceGram
import Langlands.Global.GeneralLinearResidualBlockSwapGramWeylShift

/-! # The identity contribution for unequal block ranks -/

noncomputable section

open MeasureTheory
open scoped NNReal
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
local notation "𝕜" => CommRingCat.of F
local notation "G" => groupScheme (Fin N) 𝕜
local notation "A" => AdelicGroupPoints F G
local notation "fam" => family F N
local notation "I" => blockIndex F N B
local notation "P" => StandardParabolicFamily.P (family F N) I

private local instance : IsAffine (G).X.left := isAffine_groupScheme (Fin N) 𝕜
private local instance : IsAffineHom (G).X.hom := isAffineHom_groupScheme (n := Fin N) (R := 𝕜)
private local instance : Smooth (G).X.hom := smoothStatement (Fin N) 𝕜
private local instance : LocallyOfFiniteType (G).X.hom := inferInstance
private local instance : Mono (fam).i.hom.hom.left := (fam).maximalSplit.isSplitSubtorus.mono

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

local notation "K" => standardCompactPoints F N
local notation "dK" => compactHaarProbability F G K
  (IsIwasawaCompact.isCompact (isIwasawaCompact_p_blockIndex F N B))
local notation "H" => (Fin 1 → ℝ)
local notation "V[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "Kinf" => Subgroup.comap (ContinuousMonoidHom.toMonoidHom (ofInfinite F G)) K
local notation "std" => MatrixRepresentation.standard (Fin N) 𝕜
local notation "dG" => normOneRationalQuotientHaarMeasure F G
local notation "E" => blockSwapLineCoordinates F r t
local notation "hI₀" => isIwasawaCompact_p_blockIndex F N B

open Langlands.Aubert.General.RationalPointFamily (schemeWeylCharacterAction)

omit [NumberField F] in
set_option maxHeartbeats 1500000 in
/-- The diagonal Weyl sum has only the identity for unequal blocks. -/
theorem blockSwapSourceMatching_eq_one (hrt : r ≠ t) (j : (fam).LeviMatchingWeylIndex I I) :
    j.val = 1 := by
  let w := blockSwapMatchingWeylIndex F r t
  have hw : schemeWeylCharacterAction (fam).i (w.val * j.val)⁻¹ ''
      (blockIndex F N (blockSwapTargetShape r t)).val = (I).val := by
    rw [mul_inv_rev, map_mul]
    change (schemeWeylCharacterAction (fam).i j.val⁻¹ ∘ schemeWeylCharacterAction (fam).i w.val⁻¹) '' _ = _
    rw [Set.image_comp, w.property, j.property]
  have he := (blockSwapMatchingWeylIndex_eq_or_one F r t ⟨_, hw⟩).resolve_right (fun h => hrt h.1)
  have hh : w.val * j.val = w.val := congrArg Subtype.val he
  exact mul_left_cancel (hh.trans (mul_one _).symm)

omit [NumberField F] in
private theorem weylParameter_realToComplex (c : (fam).M I ⟶ (fam).M I)
    (ret : P ⟶ (fam).M I) (param : RealCharacterParameter F P) :
    weylParameter ((fam).l I) c ret (realToComplexParameter P param) =
      realToComplexParameter P (realWeylParameter ((fam).l I) c ret param) := by
  induction param using TensorProduct.inductionOn with
  | tmul s χ => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The real source coroot values of the transported two-block line direction. -/
def blockSwapSourceDirection (c : (fam).M I ⟶ (fam).M I) (ret : P ⟶ (fam).M I)
    (α : (fam).relativeSimpleRoots I) : ℝ :=
  realParameterPairing F P
    (realWeylParameter ((fam).l I) c ret (relativeBlockParameter F B (firstBlock r t)))
    ((fam).relativeCoroot I α)

omit [NumberField F] in
theorem complexParameterPairing_sourceLine (c : (fam).M I ⟶ (fam).M I)
    (ret : P ⟶ (fam).M I) (α : (fam).relativeSimpleRoots I) (z : ℂ) :
    complexParameterPairing F P
      (weylParameter ((fam).l I) c ret (z • blockSwapLineFamilyParameter F r t))
      ((fam).relativeCoroot I α) = z * (blockSwapSourceDirection F r t c ret α : ℂ) := by
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul,
    ← realToComplexParameter_relativeBlockParameter_firstBlock F r t,
    weylParameter_realToComplex, complexParameterPairing_realToComplex]
  rfl

set_option maxHeartbeats 1500000 in
theorem blockSwapSourceIntertwiningOperator_eq
    (n : normalizerPoints (fam).i)
    (hn : (QuotientGroup.mk n : relativeWeylGroup (fam).i) = 1)
    (c : (fam).M I ⟶ (fam).M I) (ret : P ⟶ (fam).M I)
    (hw : IsWeylConjugation ((fam).p I) ((fam).l I) ((fam).p I) ((fam).l I) n.val c)
    (hret : (fam).l I ≫ ret = 𝟙 ((fam).M I))
    (φ : A → ℂ) (hφ : IsLeftInvariantUnder F G
      (parabolicQuotientSubgroup F ((fam).p I) ((fam).iU I) ((fam).l I)) φ)
    (param : ComplexCharacterParameter F P) :
    (isIwasawaCompact_p_blockIndex F N B).intertwiningOperator
      (isIwasawaCompact_p_blockIndex F N B) ((fam).iU I) ((fam).l I) ((fam).iU I)
      c ret n.val φ param = φ := by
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
    rfl hw₀ hw hproj hret m hn_eq φ hφ param g]
  exact (isIwasawaCompact_p_blockIndex F N B).intertwiningOperator_one_self
    ((fam).iU I) ((fam).rootPresentation I) proj hproj ((fam).isUnipotentRadical I) φ
    (fun x hx => hφ x (Subgroup.mem_sup_left hx)) param g

set_option maxHeartbeats 1600000 in
/-- Separation into the height weight and the constant Levi coefficient. -/
theorem blockSwapSourceGramTerm_one
    {n : normalizerPoints (fam).i} {c : (fam).M I ⟶ (fam).M I}
    {ret : P ⟶ (fam).M I} {φ : A → ℂ}
    {σ : H} {source target : V[1] → ℂ}
    (hn : (QuotientGroup.mk n : relativeWeylGroup (fam).i) = 1)
    (hw : IsWeylConjugation ((fam).p I) ((fam).l I) ((fam).p I) ((fam).l I) n.val c)
    (hret : (fam).l I ≫ ret = 𝟙 ((fam).M I))
    (hφ : IsLeftInvariantUnder F G
      (parabolicQuotientSubgroup F ((fam).p I) ((fam).iU I) ((fam).l I)) φ)
    (roots : Fin 1 ≃ (fam).relativeSimpleRoots I) (cJ : ℂ) (k : K) (x : H) :
    let W := blockSwapContourWeight source target (fun j => (blockSwapSourceDirection F r t
      c ret (roots j) : ℂ))
    blockSwapSourceGramTerm F r t B n c ret φ σ roots cJ source target k x =
      (cJ * conj ((fam).inducingLeviPairingAt I φ φ k.val)) * blockSwapGramLineValue W (σ 0) x := by
  simp only [blockSwapSourceGramTerm, blockSwapGramLineValue]
  rw [blockSwapSourceIntertwiningOperator_eq F r t n hn c ret hw hret _ hφ,
    blockSwapLineCoordinates_vertical F r t]
  simp only [complexParameterPairing_sourceLine F r t c ret]
  simp only [blockSwapContourWeight_eq_conj_coefficients source target _ σ x, map_mul,
    Complex.conj_conj]
  ring

end Langlands.Global.GeneralLinearResidual
