import Langlands.Endoscopy.Tempered.PfaffianSumStatement

/-! # Alternating the product of pairings -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Matrix Equiv Finset

namespace PfaffianSum

variable {F ι J : Type*} [Field F] [Fintype ι] [DecidableEq ι] [Fintype J]
    (e : J × Bool ≃ ι) (A : Matrix ι ι F)

private def pairs (v : ι → ι → F) (j : J) := v (e (j,false)) ⬝ᵥ A *ᵥ v (e (j,true))

private theorem update [DecidableEq J] (v : ι → ι → F) (j : J) (b : Bool) (x : ι → F) :
    ∏ k, pairs e A (Function.update v (e (j,b)) x) k =
      pairs e A (Function.update v (e (j,b)) x) j * ∏ k ∈ univ.erase j, pairs e A v k := by
  rw [← mul_prod_erase univ _ (mem_univ j)]
  congr 1
  refine prod_congr rfl fun k hk => ?_
  have h := (mem_erase.mp hk).1
  simp [pairs, e.injective.eq_iff, h]

private def pairProduct : MultilinearMap F (fun _ : ι => ι → F) F := by
  classical
  refine MultilinearMap.mk' (fun v => ∏ k, pairs e A v k) ?_ ?_
  · intro v i x y
    obtain ⟨⟨j,b⟩,rfl⟩ := e.surjective i
    rw [update, update, update, ← add_mul]
    cases b <;> simp [pairs, e.injective.eq_iff,
      add_dotProduct, mulVec_add, dotProduct_add]
  · intro v i c x
    obtain ⟨⟨j,b⟩,rfl⟩ := e.surjective i
    rw [update, update, ← smul_mul_assoc]
    cases b <;> simp [pairs, e.injective.eq_iff,
      smul_dotProduct, mulVec_smul, dotProduct_smul]

private theorem cols (g : Matrix ι ι F) :
    (pairProduct e A).alternatization (fun i j => g j i) = pfaffianSum e (gᵀ * A * g) := by
  rw [MultilinearMap.alternatization_apply]
  apply sum_congr rfl
  intro σ _
  apply congrArg (fun x : F => Perm.sign σ • x)
  change ∏ j, pairs e A (fun i => gᵀ (σ i)) j = _
  apply prod_congr rfl
  intro j _
  rw [pairs, dotProduct_mulVec]
  rfl

end PfaffianSum

open PfaffianSum

theorem pfaffianSum_laws : PfaffianSumStatement := by
  intro F _ ι _ _ J _ e A
  constructor
  · intro g
    have h : (pairProduct e A).alternatization (Pi.basisFun F ι) = pfaffianSum e A := by
      have h1 : (fun i j => (1 : Matrix ι ι F) j i) = (Pi.basisFun F ι : ι → ι → F) := by
        funext i j
        simp [Pi.basisFun_apply, Pi.single_apply, Matrix.one_apply]
      simpa only [h1, transpose_one, one_mul, mul_one] using cols e A 1
    rw [← cols, AlternatingMap.eq_smul_basis_det (Pi.basisFun F ι) (pairProduct e A).alternatization,
      _root_.smul_apply, h, Pi.basisFun_det_apply, smul_eq_mul, mul_comm]
    rw [show Matrix.of (fun i j => g j i) = gᵀ from rfl, det_transpose]
  · intro c
    unfold pfaffianSum
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro σ _
    simp only [Matrix.smul_apply, smul_eq_mul, prod_mul_distrib, prod_const, card_univ,
      mul_smul_comm]

end Langlands.Endoscopy.Tempered
