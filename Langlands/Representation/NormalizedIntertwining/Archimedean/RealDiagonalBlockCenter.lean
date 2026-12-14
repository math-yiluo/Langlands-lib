import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiagonalCenterFiber
import Langlands.Algebra.EnvelopingCharacterShift
import Langlands.Representation.Archimedean.LowerVermaFiltration

/-! # Removing the normalized trace twist on a real block -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.RealReductive Langlands.GeneralLinear Langlands.Geometric
open Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Archimedean.Kostant
open Langlands.Automorphic.ComplexPlaceParameter Langlands.Classification.SegmentProductCuspidalEmbedding
open VermaPBW VermaCentral VermaGL EnvelopingCharacterShift UniversalEnvelopingAlgebra MvPolynomial
attribute [local instance 100] LieRing.ofAssociativeRing

section Shift
variable (n : ℕ) (t : ℂ)
local notation "D" => Matrix (Fin n) (Fin n) ℂ

private def traceForm : D →ₗ[ℂ] ℂ where
  toFun X := -(X.trace * t)
  map_add' X Y := by rw [Matrix.trace_add,add_mul,neg_add]
  map_smul' c X := by simp only [Matrix.trace_smul,smul_mul_assoc,smul_neg,RingHom.id_apply]

private theorem traceForm_lie (X Y : D) : traceForm n t ⁅X,Y⁆ = 0 := by
  change -((⁅X,Y⁆ : D).trace * t) = 0
  rw [LieRing.of_associative_ring_bracket,Matrix.trace_sub,Matrix.trace_mul_comm,sub_self,zero_mul,neg_zero]

local notation "S" => shift (traceForm n t) (traceForm_lie n t)
local notation "C₀" => centerShift (traceForm n t) (traceForm_lie n t)

private theorem shift_mem (lam : Fin n → ℂ) (u : glU n)
    (hu : u ∈ lowerVermaIdeal n (fun p => lam p - t)) : S u ∈ lowerVermaIdeal n lam := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨p,q,hpq,rfl⟩ | ⟨p,rfl⟩
    · have h : traceForm n t (Matrix.single p q 1) = 0 := by
        change -((Matrix.single p q (1 : ℂ)).trace * t) = 0
        rw [Matrix.trace_single_eq_of_ne _ _ _ hpq.ne',zero_mul,neg_zero]
      rw [unitU,shift_ι,h,map_zero,add_zero]
      exact Submodule.subset_span (Or.inl ⟨p,q,hpq,rfl⟩)
    · have h : traceForm n t (Matrix.single p p 1) = -t := by
        change -((Matrix.single p p (1 : ℂ)).trace * t) = -t
        rw [Matrix.trace_single_eq_same,one_mul]
      rw [map_sub,AlgHom.commutes,unitU,shift_ι,h,map_neg,map_sub,← sub_eq_add_neg,sub_sub_sub_cancel_right]
      exact Submodule.subset_span (Or.inr ⟨p,rfl⟩)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add u v _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
  | smul a u _ hu => rw [smul_eq_mul,map_mul]; exact Submodule.smul_mem _ _ hu

private theorem shift_eval (lam : Fin n → ℂ) (z : VermaGL.center n) :
    eval lam (gamC n (C₀ z)) = eval (fun p => lam p - t) (gamC n z) := by
  have h := shift_mem n t lam _ (sub_mem_lowerVermaIdeal n _ (eval_gamC_smul_gen n z _))
  rw [map_sub,AlgHom.commutes,← centerShift_val,← Submodule.Quotient.mk_eq_zero,
    Submodule.Quotient.mk_sub,mk_eq_smul_gen,mk_eq_smul_gen,eval_gamC_smul_gen,algebraMap_smul,
    sub_eq_zero] at h
  exact smul_left_injective ℂ (gen_ne_zero n lam) h
end Shift

variable {N : ℕ} (B : BlockShape N) (s : Fin B.length → ℂ) (p : Fin B.length)
local notation "M" => blockRanks B Unit
local notation "L" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (GLProd ℂ M))
local notation "t" => s p + (blockHalfExponent B.size p : ℂ)

/-- Place a central element in the indicated block after undoing the inducing twist. -/
def realDiagonalBlockCenter : (glReal (B.size p)).envelopingCenter →ₐ[ℂ] L :=
  (matrixFactorCenterInclusion M ((),p)).comp
    ((centerShift (traceForm (B.size p) t) (traceForm_lie (B.size p) t)).comp
      (realOrdinaryMatrixCenter (B.size p)).toAlgHom)

def realDiagonalBlockParameter (μ : ∀ i, Fin (M i) → ℂ) (j : Fin (B.size p)) : ℂ :=
  μ ((),p) j - (blockHalfExponent B.size p : ℂ) - rho (B.size p) j - s p

def RealDiagonalBlockCenterStatement : Prop :=
  ∀ (μ : ∀ i, Fin (M i) → ℂ) (σ : Equiv.Perm (Fin (B.size p))) (hσ : Function.Involutive σ),
    (matrixLeviDiagonalCharacter M μ).comp (realDiagonalBlockCenter B s p) =
      realPairedNormalizedCharacter σ hσ (realDiagonalBlockParameter B s p μ)

theorem realDiagonalBlockCenter_character : RealDiagonalBlockCenterStatement B s p := by
  intro μ σ hσ
  ext z
  rw [AlgHom.comp_apply,realDiagonalBlockCenter,AlgHom.comp_apply,AlgHom.comp_apply,
    AlgEquiv.coe_toAlgHom, matrixLeviDiagonalCharacter,AlgHom.comp_apply,
    diagonalCenterPolynomial_factor,aeval_eq_eval,eval_rename,shift_eval,
    realPairedCharacterCoordinates,VermaShifted.character_apply, gamC_apply]
  congr 2
  funext j
  simp only [Function.comp_apply,realDiagonalBlockParameter]
  ring

#check RealDiagonalBlockCenterStatement
end Langlands.NormalizedIntertwining.Archimedean
