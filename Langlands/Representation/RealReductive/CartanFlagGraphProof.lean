import Langlands.Representation.RealReductive.CartanFlagGraphStatement
import Langlands.Representation.RealReductive.QuadraticTangentProof

open Module Langlands.RealReductive.AdjointEnd Langlands.LinearAlgebra.WeightedBasis
set_option autoImplicit false
namespace Langlands.RealReductive

attribute [local instance] normedRing normedAlgebra normedAlgebraReal completeSpace
  finiteDimensionalReal
attribute [local instance high] normedSpaceReal

set_option maxHeartbeats 800000 in
theorem cartanFlagGraph (L : Type*) [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] [Module ℝ L] [IsScalarTower ℝ ℂ L] [SMulCommClass ℂ ℝ L]
    (ι : Type*) [Fintype ι] : CartanFlagGraphStatement L ι := by
  let E := Module.End ℂ L
  let X := E × E × E
  intro b w k
  let s : Set X := {t | (∀ x y, t.2.1 ⁅x, y⁆ = ⁅t.2.1 x, t.2.1 y⁆) ∧
    (∀ z ∈ LieAlgebra.center ℂ L, t.2.1 z = z) ∧
    (∀ i, t.2.1 (b i) - b i ∈ Fgt b (-w) ((-w) i)) ∧ IsUpper b w t.2.2 ∧
    k * t.2.1 * t.2.2 = t.1 * (k * t.2.1)}
  obtain ⟨m, p, hp, hz, hd⟩ := quadraticTangent X s
  refine ⟨m, p, hp, fun a N T h₁ h₂ h₃ h₄ h₅ => hz _ ⟨h₁, h₂, h₃, h₄, h₅⟩, ?_⟩
  intro a N T C D U hv
  have h := (hd _ _).mp hv
  let A := LinearMap.fst ℝ E (E × E)
  let F := (LinearMap.fst ℝ E E).comp (LinearMap.snd ℝ E (E × E))
  let G := (LinearMap.snd ℝ E E).comp (LinearMap.snd ℝ E (E × E))
  let ev := fun x : L => (LinearMap.applyₗ (R := ℂ) (M₂ := L) x).restrictScalars ℝ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    let bracket : L →ₗ[ℂ] L →ₗ[ℂ] L := LinearMap.mk₂ ℂ (fun u v : L => ⁅u, v⁆)
      add_lie smul_lie lie_add (fun r u v => lie_smul r u v)
    let B := (bracket.restrictScalars₁₂ ℝ ℝ).compl₁₂
      ((ev x).comp F) ((ev y).comp F)
    have ht := h.vector B (-((ev ⁅x, y⁆).comp F)) 0 (by
      intro t ht
      change ⁅t.2.1 x, t.2.1 y⁆ + -t.2.1 ⁅x, y⁆ + 0 = 0
      rw [ht.1 x y, add_neg_cancel, add_zero])
    exact (eq_of_add_neg_eq_zero ht).symm
  · intro z hz'
    have ht := h.vector 0 ((ev z).comp F) (-z) (by
      intro t ht
      change (0 : L) + t.2.1 z + -z = 0
      rw [ht.2.1 z hz', zero_add, add_neg_cancel])
    change (0 : L) + 0 + D z = 0 at ht
    simpa using ht
  · intro i
    apply h.subspace ((Fgt b (-w) ((-w) i)).restrictScalars ℝ) ((ev (b i)).comp F) (-b i)
    intro t ht
    change t.2.1 (b i) + -b i ∈ Fgt b (-w) ((-w) i)
    rw [← sub_eq_add_neg]
    exact ht.2.2.1 i
  · intro i
    apply h.subspace ((Fge b w (w i)).restrictScalars ℝ) ((ev (b i)).comp G) 0
    intro t ht
    rw [add_zero]
    exact ht.2.2.2.1 i
  · let K := (LinearMap.mul ℝ E k).comp F
    let B := (LinearMap.mul ℝ E).compl₁₂ K G - (LinearMap.mul ℝ E).compl₁₂ A K
    have ht := h.vector B 0 0 (by
      intro t ht
      change k * t.2.1 * t.2.2 - t.1 * (k * t.2.1) + 0 + 0 = 0
      rw [ht.2.2.2.2, sub_self, add_zero, add_zero])
    change k * D * T - C * (k * N) + (k * N * U - a * (k * D)) + 0 = 0 at ht
    rw [add_zero, sub_add_sub_comm] at ht
    exact sub_eq_zero.mp ht

end Langlands.RealReductive
