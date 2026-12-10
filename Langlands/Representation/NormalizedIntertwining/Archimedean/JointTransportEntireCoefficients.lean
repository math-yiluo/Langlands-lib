import Langlands.Representation.NormalizedIntertwining.Archimedean.JointTransportDifferentiable

/-! # Joint transports with coefficients that are entire combinations -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear

/-- A family `x : ℂ → M` of vectors is an **entire combination** if it is a finite linear
combination of fixed vectors with entire coefficients. -/
def IsEntireCombination {M : Type*} [AddCommGroup M] [Module ℂ M] (x : ℂ → M) : Prop :=
  ∃ (d : ℕ) (h : Fin d → ℂ → ℂ) (w : Fin d → M),
    (∀ k, Differentiable ℂ (h k)) ∧ ∀ z, x z = ∑ k, h k z • w k

namespace IsEntireCombination

variable {M M' : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℂ M']

/-- The image of an entire combination under a fixed linear map is an entire combination. -/
theorem map {x : ℂ → M} (hx : IsEntireCombination x) (A : M →ₗ[ℂ] M') :
    IsEntireCombination fun z => A (x z) := by
  obtain ⟨d, h, w, hh, hxz⟩ := hx
  refine ⟨d, h, fun k => A (w k), hh, fun z => ?_⟩
  show A (x z) = ∑ k, h k z • A (w k)
  rw [hxz z, map_sum]
  simp only [map_smul]

/-- The pure tensor of finitely many entire combinations is an entire combination. -/
theorem tprod {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)] {x : ∀ i, ℂ → M i}
    (hx : ∀ i, IsEntireCombination (x i)) :
    IsEntireCombination fun z => PiTensorProduct.tprod ℂ fun i => x i z := by
  choose d h w hh hxz using hx
  let e := Fintype.equivFin (∀ i, Fin (d i))
  refine ⟨Fintype.card (∀ i, Fin (d i)), fun k z => ∏ i, h i (e.symm k i) z,
    fun k => PiTensorProduct.tprod ℂ fun i => w i (e.symm k i),
    fun k => Differentiable.fun_finsetProd fun i _ => hh i _, fun z => ?_⟩
  have hexp : (fun i => x i z) = fun i => ∑ k, h i k z • w i k := funext fun i => hxz i z
  show PiTensorProduct.tprod ℂ (fun i => x i z) =
    ∑ k, (∏ i, h i (e.symm k i) z) • PiTensorProduct.tprod ℂ (fun i => w i (e.symm k i))
  rw [hexp, MultilinearMap.map_sum]
  simp only [MultilinearMap.map_smul_univ]
  exact (Fintype.sum_equiv e _ _ fun a => by simp only [Equiv.symm_apply_apply])

end IsEntireCombination

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {𝕜 : ι → Type} [∀ i, RCLike (𝕜 i)]
  {N : ℕ} {B : BlockShape N} {W : Type*} [AddCommGroup W] [Module ℂ W]
  {π : ∀ i, Blocks (𝕜 i) B}

/-- **Holomorphy of joint transports with moving coefficients.** If the exponents `s t` are
holomorphic, the family `Z` has holomorphic compact pictures and the coefficient `c t ∈ W` is an
entire combination, then `jointTransport (s t) Θ (c t ⊗ ⊗_i Z t i) g` is holomorphic in `t`. -/
theorem differentiable_jointTransport_of_isEntireCombination
    (Θ : JointCoefficients W π →ₗ[ℂ] (JointLevi 𝕜 B → ℂ)) (s : ℂ → ι → Fin B.length → ℂ)
    (hs : ∀ i j, Differentiable ℂ fun t => s t i j)
    (Z : ∀ t i, inducedKFinite (π i) (s t i)) (hZ : HasHolomorphicCompactPictures s Z)
    {c : ℂ → W} (hc : IsEntireCombination c) (g : ∀ i, Langlands.GeneralLinear N (𝕜 i)) :
    Differentiable ℂ fun t =>
      jointTransport (s t) Θ (c t ⊗ₜ PiTensorProduct.tprod ℂ (Z t)) g := by
  obtain ⟨d, h, w, hh, hcz⟩ := hc
  have hval : ∀ t, jointTransport (s t) Θ (c t ⊗ₜ PiTensorProduct.tprod ℂ (Z t)) g =
      ∑ k, h k t * jointTransport (s t) Θ (w k ⊗ₜ PiTensorProduct.tprod ℂ (Z t)) g := by
    intro t
    rw [hcz t, TensorProduct.sum_tmul, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← TensorProduct.smul_tmul', map_smul, Pi.smul_apply, smul_eq_mul]
  simp only [hval]
  exact Differentiable.fun_sum fun k _ =>
    (hh k).mul (differentiable_jointTransport_tmul_tprod Θ s hs Z hZ (w k) g)

/-- **Sums of joint transports.** Let `Λ j` be linear maps from a finite tensor product
`⨂_v M v` to `W`, let `Y j v` be entire combinations in `M v`, and let `Z j` be families with
holomorphic compact pictures at holomorphic exponents `s t`. Then
`∑_j jointTransport (s t) Θ (Λ j (⊗_v Y j v t) ⊗ ⊗_i Z j t i) g` is holomorphic in `t`. -/
theorem differentiable_sum_jointTransport_of_isEntireCombination
    (Θ : JointCoefficients W π →ₗ[ℂ] (JointLevi 𝕜 B → ℂ)) (s : ℂ → ι → Fin B.length → ℂ)
    (hs : ∀ i j, Differentiable ℂ fun t => s t i j) {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M : κ → Type*} [∀ v, AddCommGroup (M v)] [∀ v, Module ℂ (M v)] {d : ℕ}
    (Λ : Fin d → (⨂[ℂ] v, M v) →ₗ[ℂ] W) (Y : Fin d → ∀ v, ℂ → M v)
    (hY : ∀ j v, IsEntireCombination (Y j v))
    (Z : Fin d → ∀ t i, inducedKFinite (π i) (s t i))
    (hZ : ∀ j, HasHolomorphicCompactPictures s (Z j))
    (g : ∀ i, Langlands.GeneralLinear N (𝕜 i)) :
    Differentiable ℂ fun t => ∑ j, jointTransport (s t) Θ
      (Λ j (PiTensorProduct.tprod ℂ fun v => Y j v t) ⊗ₜ PiTensorProduct.tprod ℂ (Z j t)) g :=
  Differentiable.fun_sum fun j _ =>
    differentiable_jointTransport_of_isEntireCombination Θ s hs (Z j) (hZ j)
      ((IsEntireCombination.tprod (hY j)).map (Λ j)) g

end Langlands.NormalizedIntertwining.Archimedean
