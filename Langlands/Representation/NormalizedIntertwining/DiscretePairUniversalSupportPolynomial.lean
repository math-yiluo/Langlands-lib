import Langlands.Group.GL.UpperBruhatCells
import Langlands.Representation.NormalizedIntertwining.CocycleRegular
import Langlands.Representation.NormalizedIntertwining.DiscretePairFibreSupportPolynomial
import Langlands.Representation.NormalizedIntertwining.ParameterPolynomialCoordinates
import Langlands.Representation.NormalizedIntertwining.UnnormalizedParameters
import Langlands.Representation.Plancherel.UnramifiedStableLimit

/-! # The two-block support polynomial over the algebra of unramified characters -/

noncomputable section

set_option autoImplicit false

namespace Langlands.NormalizedIntertwining

open Classification GeneralLinear PadicField.TopologicalData Plancherel Polynomial
open RankinSelberg Unnormalized

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) {n : ℕ} (B : BlockShape n)

local notation "T" => F.canonicalTopologicalData
private local instance : TopologicalSpace F.Carrier := (T).topology
private local instance : IsTopologicalRing F.Carrier := isTopologicalRing (T)
local notation "R" => unramifiedRegularFunctions (leviNorms F B)

/-- Place each determinant in the first diagonal entry of its block. -/
def blockDeterminantSection :
    (Fin B.length → F.Carrierˣ) →ₜ* B.leviSubgroup F.Carrier :=
  let diagonal := fun i : Fin B.length =>
    (Iwasawa.diagonalUnits (m := B.size i) (F := F.Carrier)).comp
      (MonoidHom.mulSingle (fun _ : Fin (B.size i) => F.Carrierˣ) ⟨0, B.positive i⟩)
  let blocks : (Fin B.length → F.Carrierˣ) →ₜ* B.Levi F.Carrier :=
    { toMonoidHom := MonoidHom.pi fun i => (diagonal i).comp
        (Pi.evalMonoidHom (fun _ : Fin B.length => F.Carrierˣ) i)
      continuous_toFun := continuous_pi fun i =>
        (continuous_diagonalUnits (n := B.size i) (K := F.Carrier)).comp
          ((continuous_mulSingle (A := fun _ : Fin (B.size i) => F.Carrierˣ)
            ⟨0, B.positive i⟩).comp (continuous_apply i)) }
  (ContinuousMonoidHom.toContinuousMonoidHom (B.leviEquivContinuous F.Carrier)).comp blocks

@[simp]
theorem blockDeterminants_blockDeterminantSection (x : Fin B.length → F.Carrierˣ) :
    blockDeterminants F B (blockDeterminantSection F B x) = x := by
  funext i
  change GeneralLinear.determinant ((B.leviEquiv F.Carrier).symm
    (B.leviEquiv F.Carrier (fun j => Iwasawa.diagonalUnits
      (Pi.mulSingle (⟨0, B.positive j⟩ : Fin (B.size j)) (x j)))) i) = x i
  rw [MulEquiv.symm_apply_apply]
  apply Units.ext
  change (Iwasawa.diagonalUnits
    (Pi.mulSingle (⟨0, B.positive i⟩ : Fin (B.size i)) (x i))).val.det = (x i : F.Carrier)
  rw [Iwasawa.diagonalUnits_val, Matrix.det_diagonal]
  rw [Finset.prod_eq_single (⟨0, B.positive i⟩ : Fin (B.size i))]
  · rw [Pi.mulSingle_eq_same]
  · intro j _ hj
    rw [Pi.mulSingle_eq_of_ne hj, Units.val_one]
  · simp

/-- Every unramified character of the actual block Levi is a determinant twist. -/
theorem parameterMap_surjective :
    Function.Surjective (fun s : Fin B.length → ℂ => parameterMap F B (parameterPoint T s)) := by
  intro χ
  let d := blockDeterminantSection F B
  let ξ : ParameterCharacter T (Fin B.length) :=
    ⟨χ.val.comp d, fun x hx => χ.property <| by
      rw [mem_commonNormKernel_leviNorms]
      change ∀ i, (T).normalizedAbsUnits
        (blockDeterminants F B (blockDeterminantSection F B x) i) = 1
      rw [blockDeterminants_blockDeterminantSection]
      exact (mem_commonNormKernel _ _).mp hx⟩
  obtain ⟨s, hs⟩ := parameterPoint_surjective T ξ
  refine ⟨s, ?_⟩
  change parameterMap F B (parameterPoint T s) = χ
  rw [hs]
  apply Subtype.ext
  apply ContinuousMonoidHom.ext
  intro g
  rw [parameterMap_apply]
  change χ.val (d (blockDeterminants F B g)) = χ.val g
  have hg : g * (d (blockDeterminants F B g))⁻¹ ∈ commonNormKernel (leviNorms F B) := by
    rw [mem_commonNormKernel_leviNorms, map_mul, map_inv]
    dsimp only [d]
    rw [blockDeterminants_blockDeterminantSection, mul_inv_cancel]
    intro i
    exact map_one _
  have hχ : χ.val (g * (d (blockDeterminants F B g))⁻¹) = 1 := χ.property hg
  rw [map_mul, map_inv, mul_inv_eq_one] at hχ
  exact hχ.symm

/-- A uniformizer in one diagonal entry of block `i`. -/
def blockUniformizer (i : Fin B.length) : B.leviSubgroup F.Carrier :=
  blockDeterminantSection F B (Pi.mulSingle i (T).uniformizerUnit)

/-- The regular character evaluation giving the ratio of block coordinates. -/
def segmentPairRelativeUniformizerRegular (i i' : Fin B.length) : R :=
  unramifiedEvaluationRegular (leviNorms F B)
    (blockUniformizer F B i * (blockUniformizer F B i')⁻¹)

theorem parameterRegular_segmentPairRelativeUniformizerRegular (i i' : Fin B.length) :
    parameterRegular F B (segmentPairRelativeUniformizerRegular F B i i') =
      evalRegular T (pairUniformizer T i i') := by
  change evalRegular T (blockDeterminants F B
    (blockUniformizer F B i * (blockUniformizer F B i')⁻¹)) = _
  rw [map_mul, map_inv, blockUniformizer, blockUniformizer,
    blockDeterminants_blockDeterminantSection, blockDeterminants_blockDeterminantSection,
    ← Pi.mulSingle_inv, pairUniformizer]

/-- The scalar on the open cell as a regular function of the Levi character. -/
def segmentOpenUniformizerRegular (i : Fin B.length) (Δ : Segment.{uV, uF} T) : R :=
  algebraMap ℂ R (segmentOpenUniformizerScalar Δ 0) *
    unramifiedEvaluationRegular (leviNorms F B) (blockUniformizer F B i) ^ Δ.degree

theorem regularEval_segmentOpenUniformizerRegular (i : Fin B.length)
    (Δ : Segment.{uV, uF} T) (s : Fin B.length → ℂ) :
    UnramifiedOperatorFamily.regularEval (parameterMap F B (parameterPoint T s))
      (segmentOpenUniformizerRegular F B i Δ) = segmentOpenUniformizerScalar Δ (s i) := by
  have hi : parameterRegular F B
        (unramifiedEvaluationRegular (leviNorms F B) (blockUniformizer F B i)) =
      evalRegular T (Pi.mulSingle i (T).uniformizerUnit) := by
    change evalRegular T (blockDeterminants F B (blockUniformizer F B i)) = _
    rw [blockUniformizer, blockDeterminants_blockDeterminantSection]
  have hs : UnramifiedOperatorFamily.regularEval (parameterMap F B (parameterPoint T s))
      (unramifiedEvaluationRegular (leviNorms F B) (blockUniformizer F B i)) =
        spectralPoint (T).residueCardinality (s i) := by
    change regularEval T (parameterRegular F B _) s = _
    rw [hi, regularEval_uniformizer]
  rw [segmentOpenUniformizerRegular, map_mul, map_pow, AlgHom.commutes, hs]
  simp [segmentOpenUniformizerScalar, spectralPoint]

/-- The product of the linear cut factors over the regular character algebra. -/
def segmentPairUniversalSupportPolynomial (i i' : Fin B.length)
    (Δ Δ' : Segment.{uV, uF} T) : Polynomial R :=
  ∏ j : Fin (min Δ.length Δ'.length), (X - C (
    segmentOpenUniformizerRegular F B i' Δ' *
    algebraMap ℂ R (segmentPairCutUniformizerRatio Δ Δ' (j.val + 1) 0) *
    segmentPairRelativeUniformizerRegular F B i i' ^ ((j.val + 1) * Δ.rank)))

/-- Coefficient specialization recovers the support polynomial of the complex Jacquet fibre. -/
def DiscretePairUniversalSupportPolynomialStatement : Prop :=
  ∀ (i i' : Fin B.length) (Δ Δ' : Segment.{uV, uF} T) (s : Fin B.length → ℂ),
    (segmentPairUniversalSupportPolynomial F B i i' Δ Δ').map
      (UnramifiedOperatorFamily.regularEval (parameterMap F B (parameterPoint T s))).toRingHom =
        segmentPairFibreSupportPolynomial Δ Δ' (s i) (s i')

theorem discretePairUniversalSupportPolynomial :
    DiscretePairUniversalSupportPolynomialStatement.{uF, uV} F B := by
  intro i i' Δ Δ' s
  have hrel : UnramifiedOperatorFamily.regularEval (parameterMap F B (parameterPoint T s))
      (segmentPairRelativeUniformizerRegular F B i i') =
        spectralPoint (T).residueCardinality (s i - s i') := by
    change regularEval T (parameterRegular F B _) s = _
    rw [parameterRegular_segmentPairRelativeUniformizerRegular, regularEval_pairUniformizer]
  simp only [segmentPairUniversalSupportPolynomial, segmentPairFibreSupportPolynomial,
    Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  refine Finset.prod_congr rfl fun j _ => ?_
  congr 2
  change UnramifiedOperatorFamily.regularEval (parameterMap F B (parameterPoint T s))
    (_ * _ * _) = _
  rw [map_mul, map_mul, map_pow, AlgHom.commutes, regularEval_segmentOpenUniformizerRegular, hrel,
    segmentPairCutUniformizerRatio, segmentPairCutUniformizerRatio, zero_add,
    spectralPoint_add_residue, mul_pow, Algebra.algebraMap_self_apply]
  ac_rfl

end Langlands.NormalizedIntertwining
