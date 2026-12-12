import Langlands.Covering.KazhdanPatterson.KPRankOneCell
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussComplexWeights
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussExpansionLocalSections
import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerPlaceSplittingProof

/-! # Lifts for the rank-two Whittaker comparison -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPRankTwoAdelicCoverData

open NumberField KTheory Filter
open Langlands.Covering.GenuineAutomorphic
open GeneralLinear (blockUnipotent blockUnipotent_val permutation transvectionUnit)
open GroupScheme.GeneralLinear (diagonalMatrixUnits)
open NormalizedTwoCocycle.Extension (projection sectionMap)
open KPRankTwoGaussExpansion (coefficient_pow degree_ne_zero eq_upperHom localUpper)
open scoped Classical

attribute [local instance] trivialCoefficientAction

universe u

variable {K : Type u} [Field K] [NumberField K]
  {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} (C : KPRankTwoAdelicCoverData hζ)

local notation "D" => C.datum
local notation "F" => placeCompletion K
local notation "V" => NumberFieldPlace K
local notation "E[" v "]" => NormalizedTwoCocycle.Extension
  (RestrictedProductCocycleData.localCocycle D v)
local notation "N" => transvectionUnit (0 : Fin 2) 1 (by decide)

/-- The canonical adelic unipotent lift family on the cover used in the comparison. -/
def gaussUnipotentFamily :
    letI := C.localTopology
    letI := (D).adelicTopology
    UnipotentLiftFamily (kpNumberFieldAdelicProjection D) C.rationalLift := by
  let _ := C.localTopology
  let _ := C.localTopologicalGroup
  exact kpNumberFieldUnipotentLiftFamily D C.isOpen_liftedLevel
    C.isLocalHomeomorph_projection C.rationalLift coefficient_pow C.projection_rationalLift

theorem projection_gaussLocalUpper (v : V) (x : Multiplicative (F v)) :
    projection ((D).localCocycle v) (localUpper D v x) = N (Multiplicative.toAdd x) := by
  rw [localUpper, KPRankTwoGaussExpansion.projection_upperHom]
  exact Units.ext rfl

private theorem transvection_eq_block (v : V) (x : F v) :
    N x = blockUnipotent (rfl : 1 + 1 = 2) (Matrix.of fun _ _ => x) := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  let e : Fin 1 ⊕ Fin 1 ≃ Fin 2 := finSumFinEquiv.trans (finCongr rfl)
  have h₀ : e.symm 0 = Sum.inl 0 := rfl
  have h₁ : e.symm 1 = Sum.inr 0 := rfl
  change Matrix.transvection (0 : Fin 2) 1 x i j =
    Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) (F v)) (Matrix.of fun _ _ => x) 0 1
      (e.symm i) (e.symm j)
  fin_cases i <;> fin_cases j <;>
    simp [h₀, h₁, Matrix.transvection]

/-- The canonical local upper-root lift agrees with the corresponding adelic
block lift, so its values lie in the local Whittaker unipotent subgroup. -/
theorem gaussLocalUpper_mem_whittakerLocalUnipotent (v : V) (x : Multiplicative (F v)) :
    letI := C.localTopology
    localUpper D v x ∈ kpRankTwoWhittakerLocalUnipotent D C.gaussUnipotentFamily v := by
  let _ := C.localTopology
  let _ := (D).adelicTopology
  let L := kpLocalUpperUnipotentLift D coefficient_pow v
  let T : Multiplicative (F v) →* GeneralLinear.upperUnipotent 2 (F v) :=
    upperTransvectionHom (show (0 : Fin 2) < 1 from Fin.zero_lt_one)
  have hL : L.comp T = localUpper D v := by
    apply eq_upperHom _ n (degree_ne_zero v) coefficient_pow
    intro y
    rw [MonoidHom.comp_apply]
    exact (projection_kpLocalUpperUnipotentLift D coefficient_pow v (T y)).trans
      (Units.ext rfl)
  let X : Matrix (Fin 1) (Fin 1) (F v) := Matrix.of fun _ _ => Multiplicative.toAdd x
  have hT : T x = ⟨blockUnipotent (rfl : 1 + 1 = 2) X,
      blockUnipotent_mem_upperUnipotent _ _⟩ :=
    Subtype.ext (transvection_eq_block v (Multiplicative.toAdd x))
  rw [← hL, MonoidHom.comp_apply, hT, kpRankTwoWhittakerLocalUnipotent, Subgroup.mem_comap]
  refine ⟨Multiplicative.ofAdd (X.map (kpAdeleSingle v)), ?_⟩
  rw [show Classical.decEq V = (inferInstance : DecidableEq V) from Subsingleton.elim _ _]
  exact (localEmbedding_kpLocalUpperUnipotentLift_blockUnipotent D coefficient_pow v
    (rfl : 1 + 1 = 2) (C.gaussUnipotentFamily.isUnipotentLift rfl) X).symm

section Weyl

variable [IsTotallyComplex K]

/-- At finite places use the cocycle section of the reversing permutation. At complex
places use its lift with trivial central coordinate in the split cover. -/
def gaussWeylLift : ∀ v : V, E[v]
  | .inl v => sectionMap ((D).localCocycle (.inl v)) (permutation 2 (F (.inl v)) Fin.revPerm)
  | .inr p => C.gaussComplexSplitting p (permutation 2 ℂ Fin.revPerm)

theorem projection_gaussWeylLift (v : V) :
    projection ((D).localCocycle v) (C.gaussWeylLift v) = permutation 2 (F v) Fin.revPerm := by
  cases v with
  | inl v => rfl
  | inr p =>
    let J := kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex p) 2
    apply J.injective
    rw [show J (projection ((D).localCocycle (.inr p)) (C.gaussWeylLift (.inr p))) =
      permutation 2 ℂ Fin.revPerm from C.gaussComplexSplitting_projection p _]
    symm
    apply Units.ext
    apply Matrix.ext
    intro i j
    let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex p)
    change e ((permutation 2 p.Completion Fin.revPerm).val i j) =
      (permutation 2 ℂ Fin.revPerm).val i j
    rw [GeneralLinear.permutation_entry, GeneralLinear.permutation_entry]
    split_ifs <;> simp

theorem gaussWeylLift_mem_liftedLevel (v : Langlands.Global.FinitePlace K)
    (hv : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n) :
    C.gaussWeylLift (.inl v) ∈ (D).liftedLevel (.inl v) := by
  rw [RestrictedProductCocycleData.mem_liftedLevel_iff]
  refine ⟨rfl, ?_⟩
  change permutation 2 (F (.inl v)) Fin.revPerm ∈ adelicTameLinearLevel
    (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces n) 2 (.inl v)
  rw [← permGL_eq_permutation]
  exact permGL_mem_adelicTameLinearLevel hv

theorem gaussComplexCoverEquiv_gaussWeylLift (p : InfinitePlace K) :
    C.gaussComplexCoverEquiv (IsTotallyComplex.isComplex p) (C.gaussWeylLift (.inr p)) =
      (1, permutation 2 ℂ Fin.revPerm) :=
  C.gaussComplexCoverEquiv_apply_splitting p _

end Weyl

/-- A lift of the rational diagonal to the restricted product of local covers. -/
def gaussRationalDiagonalComponents (γ : Fin 2 → Kˣ) : (D).RestrictedLocalCovers :=
  haveI : Nonempty V := ⟨Sum.inr (Classical.arbitrary (InfinitePlace K))⟩
  Classical.choose ((D).coverMap_surjective (C.rationalLift (diagonalMatrixUnits K γ)))

theorem coverMap_gaussRationalDiagonalComponents (γ : Fin 2 → Kˣ) :
    (D).coverMap (C.gaussRationalDiagonalComponents γ) =
      C.rationalLift (diagonalMatrixUnits K γ) :=
  haveI : Nonempty V := ⟨Sum.inr (Classical.arbitrary (InfinitePlace K))⟩
  Classical.choose_spec ((D).coverMap_surjective (C.rationalLift (diagonalMatrixUnits K γ)))

end Langlands.KazhdanPatterson.KPRankTwoAdelicCoverData
