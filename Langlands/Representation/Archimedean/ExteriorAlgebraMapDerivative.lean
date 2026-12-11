import Langlands.Algebra.DualExteriorCAR
import Langlands.Representation.Archimedean.ExteriorPowerDerivation
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading

/-!
# The derivative of the action of a curve of linear maps on an exterior algebra

If a curve `g(t)` of endomorphisms of a finite-dimensional complex vector space `V` starts at
the identity and has derivative `A` at `0` (in the weak sense: every coefficient
`μ(g(t) v)` has derivative `μ(A v)`), then the curve `Λ g(t)` of algebra endomorphisms of the
exterior algebra `Λ V` has, in the same weak sense, derivative at `0` the derivation of `Λ V`
extending `A`. Applied to the transposes of a curve with derivative `ad x` on a Lie algebra
`𝔤`, the derivative on `Λ 𝔤^*` is the operator `λ(x)` of `Langlands.CliffordWigner.lam`.

See `ExteriorAlgebraMapDerivative.md`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Archimedean

open Langlands.CliffordWigner

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- An endomorphism `D` of `Λ V` with `D 1 = 0` and `D(v ∧ ω) = A v ∧ ω + v ∧ D ω` acts on
products of vectors by the Leibniz rule. -/
theorem derivation_ιMulti (A : Module.End ℂ V) (D : Module.End ℂ (ExteriorAlgebra ℂ V))
    (hD1 : D 1 = 0)
    (hD : ∀ (v : V) (ω : ExteriorAlgebra ℂ V), D (ExteriorAlgebra.ι ℂ v * ω) =
      ExteriorAlgebra.ι ℂ (A v) * ω + ExteriorAlgebra.ι ℂ v * D ω) (n : ℕ) (x : Fin n → V) :
    D (ExteriorAlgebra.ιMulti ℂ n x) =
      ∑ i, ExteriorAlgebra.ιMulti ℂ n (Function.update x i (A (x i))) := by
  induction n with
  | zero => simp [ExteriorAlgebra.ιMulti_zero_apply, hD1]
  | succ n ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, hD, ih, Fin.sum_univ_succ, Finset.mul_sum,
      ExteriorAlgebra.ιMulti_succ_apply (Function.update x 0 _), Function.update_self]
    have t0 : Matrix.vecTail (Function.update x 0 (A (x 0))) = Matrix.vecTail x := by
      funext j
      simp [Matrix.vecTail]
    rw [t0]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have tj : Function.update (Matrix.vecTail x) j (A (Matrix.vecTail x j)) =
        Matrix.vecTail (Function.update x j.succ (A (x j.succ))) := by
      funext k
      simp [Matrix.vecTail, Function.update_apply]
    rw [ExteriorAlgebra.ιMulti_succ_apply (Function.update x j.succ _),
      Function.update_of_ne (Fin.succ_ne_zero j).symm, tj]

/-- **The derivative of `Λ g(t)`.** If `g(0) = 1` and `g` has weak derivative `A` at `0`, and
`D` is the derivation of `Λ V` extending `A`, then `t ↦ ℓ(Λ g(t) ω)` has derivative `ℓ(D ω)` at
`0` for every `ω ∈ Λ V` and every linear form `ℓ`. -/
theorem hasDerivAt_exteriorAlgebra_map [FiniteDimensional ℂ V] (g : ℝ → Module.End ℂ V)
    (A : Module.End ℂ V) (hg0 : g 0 = 1)
    (hg : ∀ (v : V) (μ : Module.Dual ℂ V), HasDerivAt (fun t => μ (g t v)) (μ (A v)) 0)
    (D : Module.End ℂ (ExteriorAlgebra ℂ V)) (hD1 : D 1 = 0)
    (hD : ∀ (v : V) (ω : ExteriorAlgebra ℂ V), D (ExteriorAlgebra.ι ℂ v * ω) =
      ExteriorAlgebra.ι ℂ (A v) * ω + ExteriorAlgebra.ι ℂ v * D ω)
    (ω : ExteriorAlgebra ℂ V) (ℓ : Module.Dual ℂ (ExteriorAlgebra ℂ V)) :
    HasDerivAt (fun t => ℓ (ExteriorAlgebra.map (g t) ω)) (ℓ (D ω)) 0 := by
  have hω : ω ∈ Submodule.span ℂ
      (Set.range fun x : Σ n, (Fin n → V) => ExteriorAlgebra.ιMulti ℂ x.1 x.2) := by
    rw [ExteriorAlgebra.ιMulti_span]
    exact Submodule.mem_top
  induction hω using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨n, x⟩, rfl⟩ := hz
    have h := hasDerivAt_multilinear_of_weak
      (ℓ.compAlternatingMap (ExteriorAlgebra.ιMulti ℂ n)).toMultilinearMap
      (fun t i => g t (x i)) (fun i => A (x i)) (fun i μ => hg (x i) μ)
    have h0 : (fun i => g 0 (x i)) = x := by
      funext i
      simp [hg0]
    simp only [h0, AlternatingMap.coe_multilinearMap, LinearMap.compAlternatingMap_apply] at h
    simp only [ExteriorAlgebra.map_apply_ιMulti, derivation_ιMulti A D hD1 hD, map_sum]
    exact h
  | zero =>
    simpa using hasDerivAt_const (0 : ℝ) (0 : ℂ)
  | add z z' _ _ hz hz' =>
    simp only [map_add]
    exact hz.add hz'
  | smul c z _ hz =>
    simp only [map_smul, smul_eq_mul]
    exact hz.const_mul c

/-- **The derivative of `Λ h(t)^*` on `Λ 𝔤^*`.** If a curve `h(t)` of endomorphisms of a
finite-dimensional complex Lie algebra `𝔤` starts at the identity and every coefficient
`φ(h(t) y)` has derivative `-φ(⁅x, y⁆)` at `0`, then `t ↦ ℓ(Λ h(t)^* ω)` has derivative
`ℓ(λ(x) ω)` at `0`. -/
theorem hasDerivAt_transposeMap {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
    [FiniteDimensional ℂ 𝔤] {κ : Type*} [Fintype κ] (e : Module.Basis κ ℂ 𝔤) (x : 𝔤)
    (h : ℝ → Module.End ℂ 𝔤) (h0 : h 0 = 1)
    (hh : ∀ (y : 𝔤) (φ : Module.Dual ℂ 𝔤), HasDerivAt (fun t => φ (h t y)) (-φ ⁅x, y⁆) 0)
    (ω : DualExterior 𝔤) (ℓ : Module.Dual ℂ (DualExterior 𝔤)) :
    HasDerivAt (fun t => ℓ (transposeMap (h t) ω))
      (ℓ (lam (extMul 𝔤) (contr 𝔤) e x ω)) 0 := by
  refine hasDerivAt_exteriorAlgebra_map (fun t => (h t).dualMap)
    (-(LieAlgebra.ad ℂ 𝔤 x : Module.End ℂ 𝔤).dualMap) (by rw [h0]; rfl) (fun φ μ => ?_) _
    (lam_one e x) (fun φ ω => ?_) ω ℓ
  · have key : ∀ ψ : Module.Dual ℂ 𝔤, μ ψ = ψ ((Module.evalEquiv ℂ 𝔤).symm μ) :=
      fun ψ => (Module.apply_evalEquiv_symm_apply (f := ψ) (g := μ)).symm
    have e1 : (fun t => μ ((h t).dualMap φ)) =
        fun t => φ (h t ((Module.evalEquiv ℂ 𝔤).symm μ)) :=
      funext fun t => by rw [key, LinearMap.dualMap_apply]
    have e2 : μ ((-(LieAlgebra.ad ℂ 𝔤 x : Module.End ℂ 𝔤).dualMap) φ) =
        -φ ⁅x, (Module.evalEquiv ℂ 𝔤).symm μ⁆ := by
      rw [LinearMap.neg_apply, map_neg, key, LinearMap.dualMap_apply, LieAlgebra.ad_apply]
    rw [e1, e2]
    exact hh _ φ
  · rw [lam_ι_mul]
    rfl

end Langlands.Archimedean
