import Langlands.Representation.Plancherel.FiniteSmoothFamilyLocal
import Langlands.Representation.Plancherel.CoefficientTensors

/-! # Finite smooth coefficient expansions of weak packets -/

noncomputable section

universe uG uV uX uI uJ uW

open scoped NNReal
open Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz

variable {M : Type uG} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
  {I : Type uI} (ν : I → M →* ℝ≥0ˣ)
  {J : Type uJ} [Fintype J] (e : unitaryUnramifiedCharacters ν ≃ₜ* (J → Circle))
  {X : Type uX} [TopologicalSpace X] [Monoid X]
  {W : Type uW} [Fintype W]
  (A : W → SmoothRep.{0, uG, uV} ℂ M)
  (θ : W → X →ₜ* unitaryUnramifiedCharacters ν)
  (B : ∀ s, (J → Circle) → CoefficientTensor (A s))

local notation "Unitary" => unitaryUnramifiedCharacters ν

/-- A dense identity with one finite smooth tensor family on each transported
unitary torus gives a global finite sum of fixed smooth coefficients times
scalar torus amplitudes. The index map retains each summand's representation
and its character transport. -/
theorem exists_smoothCoefficientExpansion_of_dense
    (hB : ∀ s, B s ∈ finiteSmoothFamilies J (CoefficientTensor (A s)))
    {D : Set X} (hD : Dense D) (f : X → M → ℂ)
    (hf : ∀ m : M, Continuous fun x => f x m)
    (he : ∀ x ∈ D, ∀ m : M, f x m =
      ∑ s, (((θ s x : M →ₜ* ℂˣ) m : ℂˣ) : ℂ) *
        coefficientTensorMap (A s) (B s (e (θ s x))) m) :
    ∃ (n : ℕ) (s : Fin n → W) (φ : Fin n → Unitary → ℂ)
      (c : ∀ k, CoefficientTensor (A (s k))),
      (∀ k, IsSmoothFiniteTorusFunction (φ k ∘ e.symm)) ∧
      ∀ x m, f x m = ∑ k, φ k (θ (s k) x) *
        (((θ (s k) x : M →ₜ* ℂˣ) m : ℂˣ) : ℂ) * coefficientTensorMap (A (s k)) (c k) m := by
  classical
  choose n a c hc using fun s => (mem_finiteSmoothFamilies_iff J (CoefficientTensor (A s)) (B s)).mp (hB s)
  let W' := Σ s : W, Fin (n s)
  let k := (Fintype.equivFin W').symm
  let s (j : Fin (Fintype.card W')) := (k j).1
  let φ (j : Fin (Fintype.card W')) (z : Unitary) := (a (s j) (k j).2).val (e z)
  let c' (j : Fin (Fintype.card W')) : CoefficientTensor (A (s j)) := c (s j) (k j).2
  have hsmooth (j : Fin (Fintype.card W')) : IsSmoothFiniteTorusFunction (φ j ∘ e.symm) := by
    have H : φ j ∘ e.symm = (a (s j) (k j).2).val := by
      funext z
      change (a (s j) (k j).2).val (e (e.symm z)) = _
      rw [e.apply_symm_apply]
    rw [H]
    exact (a (s j) (k j).2).property
  refine ⟨_, s, φ, c', hsmooth, fun x m => ?_⟩
  let F (x : X) := ∑ j, φ j (θ (s j) x) *
    (((θ (s j) x : M →ₜ* ℂˣ) m : ℂˣ) : ℂ) * coefficientTensorMap (A (s j)) (c' j) m
  have hφ (j : Fin (Fintype.card W')) : Continuous (φ j) :=
    (a (s j) (k j).2).property.continuous.comp e.continuous
  have hF : Continuous F := by
    unfold F
    exact continuous_finsetSum _ (fun j _ =>
      (((hφ j).comp (θ (s j)).continuous).mul
        (Units.continuous_val.comp ((continuous_eval_const m).comp
          (continuous_subtype_val.comp (θ (s j)).continuous)))).mul continuous_const)
  suffices H : (fun y => f y m) = F from congrFun H x
  apply Continuous.ext_on hD (hf m) hF
  intro y hy
  change f y m = F y
  rw [he y hy m]
  symm
  change (∑ j, φ j (θ (s j) y) * _ * _) = _
  let G (x : W') := (a x.1 x.2).val (e (θ x.1 y)) *
    (((θ x.1 y : M →ₜ* ℂˣ) m : ℂˣ) : ℂ) * coefficientTensorMap (A x.1) (c x.1 x.2) m
  calc
    _ = ∑ p : W', G p := Equiv.sum_comp k G
    _ = _ := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun w _ => ?_
      let L := (LocallyConstant.evalₗ ℂ m).comp (coefficientTensorMap (A w))
      change (∑ i, G ⟨w, i⟩) = _ * L (B w (e (θ w y)))
      rw [hc w, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]
      change (a w i).val (e (θ w y)) * _ * coefficientTensorMap (A w) (c w i) m =
        _ * ((a w i).val (e (θ w y)) * coefficientTensorMap (A w) (c w i) m)
      ring

end Langlands.HarishChandraSchwartz
