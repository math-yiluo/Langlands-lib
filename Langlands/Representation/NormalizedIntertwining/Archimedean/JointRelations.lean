import Langlands.Representation.Tensor.SimultaneousDensity
import Langlands.Representation.Archimedean.GKModuleDensity
import Langlands.Representation.NormalizedIntertwining.Archimedean.JointRealization
import Langlands.Representation.NormalizedIntertwining.Archimedean.ExponentWeightCalculus

/-! # Finite relations of archimedean Levi realizations -/

noncomputable section

open scoped TensorProduct Manifold ContDiff Matrix.Norms.Operator
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.GeneralLinear BlockUniformGrowth Stages FiniteTensor

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N} {π : Blocks F B}

private local instance : AddCommGroup (LeviCoefficients π) :=
  Module.addCommMonoidToAddCommGroup ℂ

/-- Operators supplied by the two covariance laws of a Levi realization. -/
def leviRealizationGenerators (π : Blocks F B) : Set (Module.End ℂ (LeviCoefficients π)) :=
  {A | (∃ q : ∀ i, Matrix.unitaryGroup (Fin (B.size i)) F,
      A = PiTensorProduct.map (fun i => (π i).gkRep (q i))) ∨
    ∃ i X, A = slotAlgebraHom i (blockDerivative (π i) X)}

private theorem block_interpolation {n : ℕ} (b : Block F n) (hb : b.IsIrreducibleAdmissible) :
    HasFiniteInterpolation (Set.range (GKModuleDensity.gens b.gkRep b.gkLie)) := by
  apply HasFiniteInterpolation.of_freeAlgebra
  apply GKModuleDensity.exists_freeAlgebra_eq
  refine ⟨hb.1,hb.2,fun v => ?_,fun v ℓ => kFiniteRep_continuous b.space b.smooth _ v ℓ⟩
  exact ⟨FiniteVectors.orbitSpan b.gkRep v, FiniteVectors.self_mem_orbitSpan _ _,
    kFiniteRep_isFiniteVector _ _ v, (FiniteVectors.orbitSubrepresentation b.gkRep v).apply_mem_toSubmodule⟩

/-- Compact translations and real derivatives interpolate arbitrary endomorphisms
on any finite list of Levi tensors. -/
theorem leviRealizationGenerators_interpolation (hπ : ∀ i, (π i).IsIrreducibleAdmissible) :
    HasFiniteInterpolation (k := ℂ) (U := LeviCoefficients π) (leviRealizationGenerators π) := by
  refine HasFiniteInterpolation.of_slots _ (fun i => block_interpolation (π i) (hπ i)) ?_
  rintro i A ⟨k | X, rfl⟩
  · refine Algebra.subset_adjoin (Or.inl ⟨Pi.mulSingle i k, ?_⟩)
    exact (external_mulSingle (fun j => (π j).gkRep) i k).symm
  · simp only [GKModuleDensity.gens, Sum.elim_inr]
    induction X using TensorProduct.inductionOn with
    | tmul z X =>
      have eq : z ⊗ₜ[ℝ] X = z • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [eq, map_smul, map_smul]
      exact (Algebra.adjoin ℂ (leviRealizationGenerators π)).smul_mem
        (Algebra.subset_adjoin (Or.inr ⟨i,X,rfl⟩)) z
    | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy

/-- Extension of the derivative identity from pure tensors to all coefficients. -/
theorem IsLeviRealization.slotDerivative {L : LeviCoefficients π →ₗ[ℂ] (B.Levi F → ℂ)}
    (h : IsLeviRealization L) (i : Fin B.length) (X : Matrix (Fin (B.size i)) (Fin (B.size i)) F)
    (x : LeviCoefficients π) (m : B.Levi F) :
    L (slotAlgebraHom i (blockDerivative (π i) X) x) m =
      rightDerivative (matrixModel F (B.size i)) X (fun a => L x (Function.update m i a)) (m i) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c v =>
    have he : slotAlgebraHom i (blockDerivative (π i) X) (PiTensorProduct.tprod ℂ v) =
        PiTensorProduct.tprod ℂ (Function.update v i (blockDerivative (π i) X (v i))) := by
      have he := map_slot_tprod_update i (blockDerivative (π i) X) v (v i)
      rw [Function.update_eq_self] at he
      exact he
    rw [map_smul, he, map_smul, Pi.smul_apply, h.2.2, map_smul]
    exact (congrFun (rightDerivative_smul
      ((h.1 (PiTensorProduct.tprod ℂ v)).contMDiff_update m i) c X) (m i)).symm
  | add x y hx hy =>
    rw [map_add, map_add, Pi.add_apply, hx, hy, map_add]
    exact (congrFun (rightDerivative_add ((h.1 x).contMDiff_update m i)
      ((h.1 y).contMDiff_update m i) X) (m i)).symm

variable {J J' : Type*} [Fintype J] [Fintype J']

/-- Equality of two finite sums of realized coefficients as functions is
preserved by the same linear endomorphism on all coefficients. -/
theorem IsLeviRealization.sum_eq_map (hπ : ∀ i, (π i).IsIrreducibleAdmissible)
    {L : J → LeviCoefficients π →ₗ[ℂ] (B.Levi F → ℂ)}
    {R : J' → LeviCoefficients π →ₗ[ℂ] (B.Levi F → ℂ)}
    (hL : ∀ j, IsLeviRealization (L j)) (hR : ∀ j, IsLeviRealization (R j))
    (T : Module.End ℂ (LeviCoefficients π)) {x : J → LeviCoefficients π}
    {y : J' → LeviCoefficients π} (he : ∀ m, ∑ j, L j (x j) m = ∑ j, R j (y j) m) :
    ∀ m, ∑ j, L j (T (x j)) m = ∑ j, R j (T (y j)) m := by
  have he' : ∑ j, L j (x j) = ∑ j, R j (y j) := by
    ext m
    simpa only [Finset.sum_apply] using he m
  suffices ∑ j, L j (T (x j)) = ∑ j, R j (T (y j)) by
    intro m
    simpa only [Finset.sum_apply] using congrFun this m
  refine (leviRealizationGenerators_interpolation hπ).sum_eq L R ?_ T he'
  intro A hA u v huv
  have h (m : B.Levi F) : ∑ j, L j (u j) m = ∑ j, R j (v j) m := by
    simpa only [Finset.sum_apply] using congrFun huv m
  ext m
  simp only [Finset.sum_apply]
  rcases hA with ⟨q,rfl⟩ | ⟨i,X,rfl⟩
  · simp only [fun j => (hL j).2.1 q, fun j => (hR j).2.1 q, h]
  · simp only [fun j => (hL j).slotDerivative i X, fun j => (hR j).slotDerivative i X]
    have e := congrArg (rightDerivative (matrixModel F (B.size i)) X)
      (funext fun a => h (Function.update m i a))
    rw [rightDerivative_sum_of_contMDiff _ _ (fun j => ((hL j).1 (u j)).contMDiff_update m i),
      rightDerivative_sum_of_contMDiff _ _ (fun j => ((hR j).1 (v j)).contMDiff_update m i)] at e
    exact congrFun e (m i)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {𝕜 : ι → Type} [∀ i, RCLike (𝕜 i)]
  {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  {ρ : ∀ i, Blocks (𝕜 i) B}

/-- A relation of joint realizations persists after applying a common operator
in each place. The auxiliary spaces and the realizations may differ. -/
theorem IsJointRealization.sum_eq_map (hρ : ∀ i j, (ρ i j).IsIrreducibleAdmissible)
    {Θ : JointCoefficients W ρ →ₗ[ℂ] (JointLevi 𝕜 B → ℂ)}
    {Ψ : JointCoefficients W' ρ →ₗ[ℂ] (JointLevi 𝕜 B → ℂ)}
    (hΘ : IsJointRealization Θ) (hΨ : IsJointRealization Ψ)
    (T : ∀ i, Module.End ℂ (LeviCoefficients (ρ i)))
    {c : J → W} {d : J' → W'} {x : J → ∀ i, LeviCoefficients (ρ i)}
    {y : J' → ∀ i, LeviCoefficients (ρ i)}
    (he : ∀ m, ∑ j, Θ (c j ⊗ₜ PiTensorProduct.tprod ℂ (x j)) m =
      ∑ j, Ψ (d j ⊗ₜ PiTensorProduct.tprod ℂ (y j)) m) :
    ∀ m, ∑ j, Θ (c j ⊗ₜ PiTensorProduct.tprod ℂ (fun i => T i (x j i))) m =
      ∑ j, Ψ (d j ⊗ₜ PiTensorProduct.tprod ℂ (fun i => T i (y j i))) m := by
  let act (s : Finset ι) (u : ∀ i, LeviCoefficients (ρ i)) (i : ι) :=
    if i ∈ s then T i (u i) else u i
  suffices ∀ (s : Finset ι) m, ∑ j, Θ (c j ⊗ₜ PiTensorProduct.tprod ℂ (act s (x j))) m =
      ∑ j, Ψ (d j ⊗ₜ PiTensorProduct.tprod ℂ (act s (y j))) m by
    simpa only [act, Finset.mem_univ, ite_true] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa only [act, Finset.notMem_empty, ite_false] using he
  | @insert i s hi ih =>
    intro m
    have step (u : ∀ i, LeviCoefficients (ρ i)) :
        Function.update (act s u) i (T i (act s u i)) = act (insert i s) u := by
      funext k
      by_cases hk : k = i
      · subst k
        simp [act, hi]
      · simp [act, hk]
    have h := IsLeviRealization.sum_eq_map (hρ i)
      (fun j => hΘ i (c j) (act s (x j)) m) (fun j => hΨ i (d j) (act s (y j)) m)
      (T i) (x := fun j => act s (x j) i) (y := fun j => act s (y j) i)
      (by
        intro a
        simpa only [slotRealization_apply, Function.update_eq_self] using ih (Function.update m i a)) (m i)
    simpa only [slotRealization_apply, Function.update_eq_self, step] using h

end Langlands.NormalizedIntertwining.Archimedean
