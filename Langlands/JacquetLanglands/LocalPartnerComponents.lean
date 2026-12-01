import Langlands.JacquetLanglands.RationalMatchingParameters
import Langlands.BushnellKutzko.PureStratumTopNonsplitProof

/-!
# The local centralizer isomorphism on values of rational polynomials

Let `K` be a nonarchimedean local field containing a field `F`, `A` an `F`-algebra and
`t : K ⊗ A ≃ Δ` a chart onto a central division algebra over `K`. For corresponding elements
`γ ∈ GL_n(K)`, `γ' ∈ Δˣ` that are the images of `g ∈ M_n(F)` and `g' ∈ A`, the isomorphism
`Corresponds.centralizerEquiv` of their centralizers sends the image of `P(g)` to the image
of `P(g')` for every polynomial `P` over `F`.
-/

noncomputable section

set_option autoImplicit false

open Polynomial
open scoped TensorProduct

namespace Langlands.JacquetLanglands

open Langlands.BaseChange (glCentralizer)

section Algebra

variable {F K A Δ : Type} [Field F] [Field K] [Algebra F K] [Ring A] [Algebra F A]
  [Ring Δ] [Algebra K Δ]

/-- A chart of `K ⊗ A` sends `1 ⊗ P(g')` to the value at `t(1 ⊗ g')` of the image of `P`. -/
theorem chart_one_tmul_aeval_map (t : K ⊗[F] A ≃ₐ[K] Δ) (g' : A) (P : F[X]) :
    t (1 ⊗ₜ[F] aeval g' P) = aeval (t (1 ⊗ₜ[F] g')) (P.map (algebraMap F K)) := by
  let ψ : A →+* Δ := (t : K ⊗[F] A →+* Δ).comp
    (Algebra.TensorProduct.includeRight : A →ₐ[F] K ⊗[F] A).toRingHom
  have h : (algebraMap K Δ).comp (algebraMap F K) = ψ.comp (algebraMap F A) := by
    ext c
    change algebraMap K Δ (algebraMap F K c) = t (1 ⊗ₜ[F] algebraMap F A c)
    have h1 : (1 : K) ⊗ₜ[F] algebraMap F A c = algebraMap K (K ⊗[F] A) (algebraMap F K c) := by
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one,
        TensorProduct.tmul_smul, TensorProduct.smul_tmul', ← Algebra.algebraMap_eq_smul_one]
      rfl
    rw [h1, AlgEquiv.commutes]
  exact map_aeval_eq_aeval_map h P g'

end Algebra

section Topology

variable {F K A Δ : Type} [Field F] [Field K] [Algebra F K] [Ring A] [Algebra F A]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CharZero K]
  [DivisionRing Δ] [Algebra K Δ] [FiniteDimensional K Δ] [Algebra.IsCentral K Δ]
  [TopologicalSpace Δ] [IsModuleTopology K Δ] {n : ℕ} {γ : GeneralLinear n K} {γ' : Δˣ}

/-- The isomorphism of the centralizers of corresponding elements sends the image of `P(g)`
to the image of `P(g')`. -/
theorem Corresponds.centralizerEquiv_apply_rational_aeval (h : Corresponds K Δ γ γ')
    (t : K ⊗[F] A ≃ₐ[K] Δ) (g : Matrix (Fin n) (Fin n) F) (g' : A)
    (hγ : γ.val = g.map (algebraMap F K)) (hγ' : γ'.val = t (1 ⊗ₜ[F] g')) (P : F[X])
    (u : glCentralizer γ) (hu : u.val.val = (aeval g P).map (algebraMap F K)) :
    (h.centralizerEquiv u).val.val = t (1 ⊗ₜ[F] aeval g' P) := by
  rw [chart_one_tmul_aeval_map, ← hγ']
  apply h.centralizerEquiv_apply_aeval
  rw [hu, hγ, Langlands.BushnellKutzko.aeval_matrix_map_map, RingHom.mapMatrix_apply]

end Topology

end Langlands.JacquetLanglands
