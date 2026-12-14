import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateProjective

/-! # A finite dual system for scalar extension of endomorphisms -/

set_option autoImplicit false
open scoped TensorProduct
open TensorProduct

namespace Langlands.Shimura.PEL.KottwitzPointCount

theorem virtualProjectiveEnd (B W V : Type) [CommRing B] [CommRing W]
    [Algebra B W] [AddCommGroup V] [Module B V] [Module.Finite B V]
    [Module.Projective B V] : VirtualProjectiveEndStatement B W V := by
  obtain ⟨n, p, i, _, _, h⟩ := Module.Finite.exists_comp_eq_id_of_projective B V
  let b := Pi.basisFun B (Fin n)
  let v := fun j => p (b j)
  let l := fun j => (b.coord j).comp i
  have dual (x : V) : ∑ j, l j x • v j = x := by
    simp only [l, v, LinearMap.comp_apply, Module.Basis.coord_apply, ← map_smul, ← map_sum,
      Module.Basis.sum_repr]
    exact LinearMap.congr_fun h x
  let F := LinearMap.tensorProductEnd B W V
  let r : Fin n → V →ₗ[B] Module.End B V := fun j => LinearMap.smulRightₗ (l j)
  let G := fun T : Module.End W (W ⊗[B] V) =>
    ∑ j, (r j).baseChange W (T (1 ⊗ₜ[B] v j))
  have eval (a c : W) (f : Module.End B V) (x : V) :
      F (a ⊗ₜ[B] f) (c ⊗ₜ[B] x) = (a * c) ⊗ₜ[B] f x := rfl
  change Function.Bijective F
  refine Function.bijective_iff_has_inverse.mpr ⟨G, ?_, ?_⟩
  · intro z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [G, map_add, LinearMap.add_apply, Finset.sum_add_distrib] at *; rw [hx, hy]
    | tmul a f =>
      simp only [G, eval, mul_one, LinearMap.baseChange_tmul, ← TensorProduct.tmul_sum]
      congr 1
      apply LinearMap.ext
      intro x
      simp only [LinearMap.sum_apply, r, LinearMap.smulRightₗ_apply_apply, ← map_smul,
        ← map_sum, dual]
  · have aux (j : Fin n) (y : W ⊗[B] V) (c : W) (x : V) :
        F ((r j).baseChange W y) (c ⊗ₜ[B] x) = c • l j x • y := by
      induction y using TensorProduct.inductionOn with
      | add u v hu hv => simp [hu, hv, smul_add]
      | tmul a u =>
        rw [LinearMap.baseChange_tmul, eval, mul_comm]
        simp [r, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
    intro T
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | add u v hu hv => simp [hu, hv]
    | tmul c x =>
      have lin (d : B) (u : W ⊗[B] V) : d • T u = T (d • u) :=
        ((T.restrictScalars B).map_smul d u).symm
      simp only [G, map_sum, LinearMap.sum_apply, aux]
      simp only [lin, ← TensorProduct.tmul_smul, ← map_smul, ← map_sum,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← TensorProduct.tmul_sum, dual]

end Langlands.Shimura.PEL.KottwitzPointCount
