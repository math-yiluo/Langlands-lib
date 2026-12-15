import Langlands.Representation.NormalizedIntertwining.Archimedean.RealPositiveSingletonRotation
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealTemperedUnitarizable
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentQuotientSelf
import Langlands.Representation.Unitary.CountableDualAdmissible

/-! # Projection onto the lowest compact weight for a real discrete series -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace Langlands.NormalizedIntertwining.Archimedean.SingleTranslation.Singleton
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GroupScheme.GeneralLinear Langlands.Automorphic
open Langlands.GeneralLinear Langlands.Geometric Langlands.Archimedean.Kostant
open VoganThetaParabolic JacquetTranslation RealBlockRotation
open GLTwoLowestVector GLTwoHolomorphic GLTwoWeightVectors GLTwoDiscreteRealization
open Langlands.LocalFactor.Archimedean Langlands.CountableDual
open scoped TensorProduct Matrix.Norms.Operator ComplexConjugate
attribute [local instance 100] LieRing.ofAssociativeRing
open private swap0 swap1 grade0 grade1 evaluate from Langlands.Representation.NormalizedIntertwining.Archimedean.RealPositiveSingletonHead
open private plusCoefficient minusCoefficient from Langlands.Representation.RealReductive.Vogan.BlockRealParabolicCoordinates

local notation "R" => glReal 2
local notation "L" => RealReductiveGroup.complexLieAlgebra (glReal 2)
local notation "M" => Matrix (Fin 2) (Fin 2) ℂ
local notation "N" => Matrix (Fin 2) (Fin 2) ℝ
local notation "σ" => mergedComplexLeviPairing 1
local notation "hσ" => mergedComplexLeviPairing_involutive 1
local notation "e" => mergedComplexLeviGrade 1
local notation "A" => glRealPairedLieMatrix σ hσ
local notation "J" => rotationGenerator 2 0
local notation "G" => Langlands.GeneralLinear 2 ℝ
local notation "Z" => ((1 : ℂ) ⊗ₜ[ℝ] realGenerator 1)
local notation "T" => ((1 : ℂ) ⊗ₜ[ℝ] realGenerator (J))
local notation "U" => ((1 : ℂ) ⊗ₜ[ℝ] realGenerator e11 - Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] realGenerator e12))

private theorem rot_deriv (z : ℂ) (k : ℕ) (g : G) :
    rightDerivative (matrixModel ℝ 2) (J) (lowestVector z k) g =
      (k * Complex.I) * lowestVector z k g := by
  have hb := bottomEntry_ne_zero (GLTwoLowestVector.det_ne_zero g)
  rw [rightDerivative_lowestVector]
  have ht : ((J).trace : ℂ) = 0 := by simp [rotationGenerator, Matrix.trace_fin_two]
  have h : bottomEntry ((g : N) * (J)) = -Complex.I * bottomEntry (g : N) := by
    simp [bottomEntry,rotationGenerator,Matrix.mul_apply,Fin.sum_univ_two]
    linear_combination -((g : N) 1 0 : ℂ) * Complex.I_mul_I
  rw [ht,h]
  field_simp
  ring

variable (d : ComplexCharacterData)
local notation "k₀" => (d.weight.natAbs + 1)
local notation "ds" => [RealBlock.induced d]
local notation "S" => kFiniteFunctions (realStandardModule 2 ds) (unitaryCompact ℝ 2)
local notation "π" => realStandardLie 2 ds
local notation "B₀" => shape (Nat.succ_pos 0)
local notation "tr" => realFlagTrace B₀ (positiveDiagonal 0 0 d) σ hσ

private def low : S :=
  ⟨lowestVector d.exponent k₀,
    Submodule.mem_inf.mpr ⟨lowestVector_mem_realStandardModule d _ rfl, by
      rw [lowestVector_eq_weightVector]
      exact weightVector_mem_kFiniteVectors _ _ _ _⟩⟩

private theorem low_ne : low d ≠ 0 := by
  intro h
  have h1 := congrArg (fun v : S => (v : G → ℂ) 1) h
  change lowestVector d.exponent k₀ 1 = 0 at h1
  rw [lowestVector_eq_weightVector, weightVector_one] at h1
  exact one_ne_zero h1

private theorem low_actions :
    π (1 ⊗ₜ[ℝ] (1 : N)) (low d) = (2 * d.exponent) • low d ∧
    π (1 ⊗ₜ[ℝ] (J)) (low d) = ((↑(k₀) : ℂ) * Complex.I) • low d ∧
    π (1 ⊗ₜ[ℝ] e11) (low d) + Complex.I • π (1 ⊗ₜ[ℝ] e12) (low d) =
      (d.exponent + (↑(k₀) : ℂ)/2) • low d := by
  refine ⟨?_,?_,?_⟩ <;> apply Subtype.ext <;> funext g <;>
    simp only [Submodule.coe_add,Submodule.coe_smul,realStandardLie_one_tmul_apply_coe,
      Pi.smul_apply,Pi.add_apply,smul_eq_mul,low]
  · exact rightDerivative_one_lowestVector _ _ _
  · exact rot_deriv _ _ _
  · linear_combination (1/2 : ℂ) * isHoloEigen_lowestVector d.exponent k₀ g

private theorem functional_on_generators (hr : realRank ds = 2) (hu : IsRealUnitaryDiscreteBlock (.induced d)) :
    ∃ p : (S) →ₗ[ℂ] ℂ, p ≠ 0 ∧
      (∀ x, p (π (1 ⊗ₜ[ℝ] (1 : N)) x) = (2 * d.exponent) * p x) ∧
      (∀ x, p (π (1 ⊗ₜ[ℝ] (J)) x) = ((↑(k₀) : ℂ) * Complex.I) * p x) ∧
      ∀ x, p (π (1 ⊗ₜ[ℝ] e11) x) - Complex.I * p (π (1 ⊗ₜ[ℝ] e12) x) =
        (d.exponent - (↑(k₀) : ℂ)/2) * p x := by
  have ht : ∀ x ∈ ds, realBlockExponent x = 0 := by simpa using hu.1
  have hc : conj d.exponent = -d.exponent := by
    have hz : d.exponent.re = 0 := hu.1
    apply Complex.ext <;> simp [hz]
  obtain ⟨β,hβ⟩ := realStandard_isUnitarizable_of_tempered hr ht
  obtain ⟨hz,hj,he⟩ := low_actions d
  let p := rightFunctional β.toInnerProductCore (low d)
  refine ⟨p,?_,?_,?_,?_⟩
  · intro hp
    apply low_ne d
    apply β.definite
    change p (low d) = 0
    rw [hp,LinearMap.zero_apply]
  · intro x
    have h := hβ (1 : N) (low d) x
    rw [hz,β.smul_left] at h
    simp only [map_mul,map_ofNat,hc] at h
    simp only [p,rightFunctional_apply]
    linear_combination h
  · intro x
    have h := hβ (J) (low d) x
    rw [hj,β.smul_left] at h
    simp only [map_mul,map_natCast,Complex.conj_I] at h
    simp only [p,rightFunctional_apply]
    linear_combination h
  · intro x
    have h := congrArg (fun v => β.inner v x) he
    simp only [β.add_left,β.smul_left,Complex.conj_I,map_add,map_div₀,map_natCast,map_ofNat,hc] at h
    simp only [p,rightFunctional_apply]
    linear_combination hβ e11 (low d) x - Complex.I * hβ e12 (low d) x - h

private theorem center_coord : A (Z) = 1 := by
  rw [glRealPairedLieMatrix_tmul,one_smul]
  have h : ((realGenerator 1 : N).map Complex.ofReal) = 1 := by
    change (1 : N).map Complex.ofReal = 1
    ext i j
    simp [Matrix.one_apply,apply_ite Complex.ofReal]
  rw [h,mul_one,Units.inv_mul]

private theorem skew_coord : A (T) = Complex.I • (!![1,0;0,-1] : M) := by
  rw [rotation_coord,map_smul,LieEquiv.apply_symm_apply]

private theorem holo_coord : A (U) = (!![0,-Complex.I;0,1] : M) := by
  rw [map_sub,map_smul,glRealPairedLieMatrix_tmul,glRealPairedLieMatrix_tmul,one_smul,one_smul,
    ← Matrix.smul_mul,← Matrix.mul_smul,← Matrix.sub_mul,← Matrix.mul_sub]
  let B := blockPairedBasisUnit σ hσ
  have hb : ((realGenerator e11 : N).map Complex.ofReal -
      Complex.I • (realGenerator e12 : N).map Complex.ofReal) * (B : M) =
      (B : M) * (!![0,-Complex.I;0,1] : M) := by
    rw [show (B : M) = blockPairedBasis σ from rfl]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [blockPairedBasis,plusCoefficient,minusCoefficient,realGenerator,e11,e12,
        Equiv.Perm.permMatrix,swap0,swap1,Matrix.mul_apply,Fin.sum_univ_two] <;>
      ring_nf <;> simp [Complex.I_sq]
  rw [mul_assoc,hb,← mul_assoc,Units.inv_mul,one_mul]

private theorem decompose (Y : L) (hy : (A Y).BlockTriangular (OrderDual.toDual ∘ e)) :
    ∃ a b c : ℂ, Y = a • (Z) + b • (T) + c • (U) := by
  have h : A Y 1 0 = 0 := hy (show e 1 < e 0 by rw [grade0,grade1]; decide)
  let c := Complex.I * A Y 0 1
  refine ⟨(A Y 0 0 + A Y 1 1 - c)/2,
    -Complex.I * (A Y 0 0 - A Y 1 1 + c)/2,c,?_⟩
  apply (show Function.Injective (A) from (A).injective)
  simp only [map_add,map_smul,center_coord,skew_coord,holo_coord]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [c,h] <;>
    ring_nf <;> simp [Complex.I_sq,Complex.I_pow_three] <;> ring

private theorem standard_functional (hr : realRank ds = 2) (hu : IsRealUnitaryDiscreteBlock (.induced d)) :
    ∃ p : (S) →ₗ[ℂ] ℂ, p ≠ 0 ∧ ∀ Y : L, (A Y).BlockTriangular (OrderDual.toDual ∘ e) →
      ∀ x, p (π (complexInclusion (R) Y) x) = tr Y * p x := by
  obtain ⟨p,hp,hz,hj,he⟩ := functional_on_generators d hr hu
  have hz' (x) : p (π (complexInclusion (R) (Z)) x) = 2 * d.exponent * p x := hz x
  have hj' (x) : p (π (complexInclusion (R) (T)) x) = (↑(k₀) : ℂ) * Complex.I * p x := hj x
  have he' (x) : p (π (complexInclusion (R) (U)) x) = (d.exponent - (↑(k₀) : ℂ)/2) * p x := by
    simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
    exact he x
  refine ⟨p,hp,?_⟩
  intro Y hy x
  obtain ⟨a,b,c,hY⟩ := decompose Y hy
  have hm : (d.weight.natAbs : ℂ) = d.weight := by
    rw [← Int.cast_natCast,Int.natAbs_of_nonneg (show 0 < d.weight from hu.2).le]
  rw [hY,evaluate]
  simp only [map_add,map_smul,center_coord,skew_coord,holo_coord,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hz',hj',he']
  simp [hm,-mul_eq_mul_right_iff]
  ring

variable (δ : Block ℝ 2)

private theorem descending_functional (hδ : δ.IsIrreducibleAdmissible)
    (hp : IsRealLanglandsParameter δ ds) (hu : IsRealUnitaryDiscreteBlock (.induced d)) :
    ∃ p : (descending 0 δ).Space →ₗ[ℂ] ℂ, p ≠ 0 ∧ ∀ Y : L,
      (A Y).BlockTriangular (OrderDual.toDual ∘ e) → ∀ x,
        p ((descending 0 δ).lieAction Y x) = tr Y * p x := by
  have ht : ∀ x ∈ ds, realBlockExponent x = 0 := by simpa using hu.1
  obtain ⟨p,hn,hp'⟩ := standard_functional d hp.1 hu
  obtain ⟨u,hu'⟩ := exists_realTemperedBlockEquiv hδ hp ht
  obtain ⟨_,q,hq,sq⟩ := isSegmentQuotient_self_zero δ hδ (by decide) (Nat.mul_two 1)
  have hq' : (descending 0 δ).Intertwines (realBlockPairModule δ) q := by
    obtain ⟨hk,hl⟩ := mem_coefficientIntertwiners.mp hq
    exact ⟨fun g x => hk _ x,fun Y x => hl _ x⟩
  have hi (Y : L) (x : δ.KFinite) : u.symm ((realBlockPairModule δ).lieAction Y x) =
      π (complexInclusion (R) Y) (u.symm x) := by
    apply u.injective
    rw [LinearEquiv.apply_symm_apply]
    change δ.gkLie _ x = u.toLinearMap _
    rw [hu'.map_realStandardLie]
    simp
  refine ⟨p.comp (u.symm.toLinearMap.comp q),?_,?_⟩
  · intro h
    apply hn
    ext x
    obtain ⟨y,hy⟩ := sq (u x)
    have hx : p (u.symm (q y)) = 0 := DFunLike.congr_fun h y
    rwa [hy,LinearEquiv.symm_apply_apply] at hx
  · intro Y hy x
    change p (u.symm (q ((descending 0 δ).lieAction Y x))) = tr Y * p (u.symm (q x))
    rw [hq'.2,hi]
    exact hp' Y hy _

/-- For a real discrete series of size two and a segment of length one, the
positive coefficient line induces an irreducible module receiving a nonzero
map from the descending singleton, under the hypotheses of the head criterion. -/
def PositiveSingletonHead (d : ComplexCharacterData) (δ : Block ℝ 2) : Prop :=
  RealPositiveSegmentHead 0 d δ

theorem positiveSingletonHead : PositiveSingletonHead d δ := by
  apply functionalReduction d δ
  intro hδ hp hu Q W hq _ hb ha
  obtain ⟨p,hn,hl⟩ := descending_functional d δ hδ hp hu
  obtain ⟨b⟩ := hb
  apply lieFunctionalReduction Q W δ hq (b.symm.toLinearMap.comp p)
  · intro h
    apply hn
    apply LinearMap.ext
    intro x
    have hx : b.symm (p x) = 0 := DFunLike.congr_fun h x
    exact b.symm.injective (hx.trans (map_zero b.symm).symm)
  · intro Y x
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,ha,hl Y.val ((hq _).mp Y.prop)]
    rw [← smul_eq_mul,map_smul]

#check PositiveSingletonHead
end Langlands.NormalizedIntertwining.Archimedean.SingleTranslation.Singleton
