import Langlands.Algebra.AdjointCentralizerBaseChange
import Langlands.Algebra.AdjointTransverseBaseChange
import Langlands.Algebra.ComplexifiedLieRegular
import Langlands.Algebra.NestedAdjointEngel
import Langlands.LinearAlgebra.RootLinePolynomialHarmonic
import Mathlib.Algebra.Lie.Weights.RootSystem
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # The common Cartan at a regular centralizer parameter -/

open Function LieAlgebra LieModule LieSubalgebra Module TensorProduct
open scoped TensorProduct

noncomputable section

namespace Langlands.Algebra

open Langlands.LinearAlgebra

section Root

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L] (t : L)

local notation "H" => adjointCentralizer (K := K) t

/-- Every root is nonzero on the parameter when its centralizer is a
splitting Cartan subalgebra. -/
theorem rootLineForm_ne_zero_on_cartanCentralizer
    [(adjointCentralizer (K := K) t).IsCartanSubalgebra]
    [IsTriangularizable K (adjointCentralizer (K := K) t) L]
    (i : RootLines (IsKilling.rootSystem H)) :
    rootLineForm (IsKilling.rootSystem H) i ⟨t, lie_self t⟩ ≠ 0 := by
  intro hz
  let a := rootLineRepresentative (IsKilling.rootSystem H) i
  change a.1 ⟨t, lie_self t⟩ = 0 at hz
  obtain ⟨x, hx, hx0⟩ := a.1.exists_ne_zero
  have hxH : x ∈ H := by
    apply (mem_adjointCentralizer_iff t x).mpr
    have htx : ⁅t, x⁆ = a.1 ⟨t, lie_self t⟩ • x :=
      IsKilling.lie_eq_smul_of_mem_rootSpace hx (⟨t, lie_self t⟩ : H)
    rw [htx, hz, zero_smul]
  apply (H).isNonZero_coe_root a
  funext y
  have hxy : ⁅(y : L), x⁆ = a.1 y • x := IsKilling.lie_eq_smul_of_mem_rootSpace hx y
  have hbr : ⁅(y : L), x⁆ = 0 :=
    congrArg ((↑) : H → L) (trivial_lie_zero H H y ⟨x, hxH⟩)
  rw [hbr] at hxy
  exact (smul_eq_zero.mp hxy.symm).resolve_right hx0

end Root

section Real

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] {s : L}
  (t : adjointCentralizer (K := ℝ) s)

local notation "LC" => ℂ ⊗[ℝ] L
local notation "sC" => TensorProduct.tmul ℝ (1 : ℂ) s
local notation "tC" => TensorProduct.tmul ℝ (1 : ℂ) (t : L)
local notation "Z" => adjointCentralizer (K := ℝ) s
local notation "W" => adjointCentralizer (K := ℝ) t
local notation "Y" => adjointCentralizer (K := ℝ) (t : L)
local notation "ComplexCartan" => adjointCentralizer (K := ℂ) tC

/-- The nested real centralizer extends to the ambient complex centralizer
of `t` when the action of `t` on the first transverse range is invertible. -/
def complexifiedNestedAdjointCentralizerEquiv (hs : (ad ℝ L s).IsSemisimple)
    (ht : IsUnit (adjointCentralizerTransverseAction s t)) : ℂ ⊗[ℝ] W ≃ₗ[ℂ] ComplexCartan :=
  ((nestedAdjointCentralizerEquiv t hs ht).baseChange ℝ ℂ W Y).trans
    (adjointCentralizerBaseChangeEquiv (A := ℂ) (t : L)).toLinearEquiv

@[simp]
theorem coe_complexifiedNestedAdjointCentralizerEquiv_tmul (hs : (ad ℝ L s).IsSemisimple)
    (ht : IsUnit (adjointCentralizerTransverseAction s t)) (a : ℂ) (y : W) :
    (complexifiedNestedAdjointCentralizerEquiv t hs ht (a ⊗ₜ[ℝ] y) : LC) =
      a ⊗ₜ[ℝ] ((y : Z) : L) := by
  simp only [complexifiedNestedAdjointCentralizerEquiv, LinearEquiv.trans_apply,
    LinearEquiv.baseChange_tmul, LieEquiv.coe_toLinearEquiv,
    coe_adjointCentralizerBaseChangeEquiv_tmul, coe_nestedAdjointCentralizerEquiv_apply]

variable [IsKilling ℂ (ℂ ⊗[ℝ] L)]

/-- A real parameter regular in the complexified first centralizer has a
Cartan complex centralizer on the transverse invertible locus. -/
theorem isCartanSubalgebra_complexifiedAdjointCentralizer
    (hs : (ad ℝ L s).IsSemisimple) (ht : IsUnit (adjointCentralizerTransverseAction s t))
    (hreg : LieAlgebra.IsRegular ℂ ((1 : ℂ) ⊗ₜ[ℝ] t)) : (ComplexCartan).IsCartanSubalgebra := by
  let v := adjointCentralizerBaseChangePoint (K := ℝ) (A := ℂ) t
  let e := adjointCentralizerBaseChangeEquiv (K := ℝ) (A := ℂ) s
  have hev : e ((1 : ℂ) ⊗ₜ[ℝ] t) = v := by
    apply Subtype.ext
    exact coe_adjointCentralizerBaseChangeEquiv_tmul s 1 t
  have hRegC := isCartanSubalgebra_engel_of_isRegular hreg
  have hV : (engel ℂ v).IsCartanSubalgebra := by
    refine ⟨?_, normalizer_engel ℂ v⟩
    rw [← hev, ← engel_map_of_lieEquiv e]
    let e' := LieSubalgebra.equivMapOfInjective (f := e.toLieHom)
      (K := engel ℂ ((1 : ℂ) ⊗ₜ[ℝ] t)) e.injective
    exact e'.nilpotent_iff_equiv_nilpotent.mp hRegC.nilpotent
  have hsC : (ad ℂ LC sC).IsSemisimple := by
    rw [show ad ℂ LC sC = (ad ℝ L s).baseChange ℂ from LieModule.toEnd_baseChange ℝ ℂ L L s]
    exact isSemisimple_baseChange (ad ℝ L s) hs
  have hv : IsUnit (adjointCentralizerTransverseAction sC v) := by
    rw [LinearMap.isUnit_iff_isUnit_det]
    change IsUnit (LinearMap.det (adjointCentralizerTransverseAction sC
      (adjointCentralizerBaseChangePoint t)))
    rw [det_adjointCentralizerTransverseAction_baseChange (A := ℂ)]
    exact (LinearMap.isUnit_det _ ht).map (algebraMap ℝ ℂ)
  let : (engel ℂ tC).IsCartanSubalgebra :=
    isCartanSubalgebra_engel_nestedAdjointCentralizer v hsC hv hV
  have htS : (ad ℂ LC tC).IsSemisimple :=
    IsKilling.isSemisimple_ad_of_mem_isCartanSubalgebra (H := engel ℂ tC) (self_mem_engel ℂ tC)
  rw [← engel_eq_adjointCentralizer_of_isSemisimple htS]
  infer_instance

/-- Semisimplicity of the complex adjoint action at a Cartan parameter
descends to its adjoint action inside the real first centralizer. -/
theorem isSemisimple_ad_of_complexifiedCartanCentralizer
    [(adjointCentralizer (K := ℂ) (TensorProduct.tmul ℝ (1 : ℂ) (t : L))).IsCartanSubalgebra] :
    (ad ℝ Z t).IsSemisimple := by
  have htC : (ad ℂ LC tC).IsSemisimple :=
    IsKilling.isSemisimple_ad_of_mem_isCartanSubalgebra (H := ComplexCartan)
      ((mem_adjointCentralizer_iff tC tC).mpr (lie_self tC))
  rw [show ad ℂ LC tC = (ad ℝ L (t : L)).baseChange ℂ from
    LieModule.toEnd_baseChange ℝ ℂ L L (t : L)] at htC
  have htR : (ad ℝ L (t : L)).IsSemisimple :=
    isSemisimple_of_baseChange (ad ℝ L (t : L)) htC
  have hinv : (Z).toSubmodule ∈ (ad ℝ L (t : L)).invtSubmodule :=
    fun _ hy ↦ (Z).lie_mem t.2 hy
  exact htR.restrict hinv

end Real

end Langlands.Algebra
