import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.SimpleModule.Isotypic
import Mathlib.RingTheory.SimpleModule.Rank

/-! # Finite lists of simple factors for bounded-dimensional modules -/

noncomputable section

namespace Langlands.Algebra

open Function Module

universe u v w

/-- Over a fixed semisimple algebra, every finite-dimensional module is
isomorphic to a product of a list drawn from one finite family of simple ideals.
The length of the list is bounded by the module's vector space dimension. -/
def SemisimpleModuleFiniteTypesStatement : Prop :=
  ∀ (F : Type u) [Field F] (R : Type v) [Ring R] [Algebra F R] [IsSemisimpleRing R],
    ∃ (k : ℕ) (S : Fin k → Ideal R), (∀ i, IsSimpleModule R (S i)) ∧
      ∀ (M : Type w) [AddCommGroup M] [Module F M] [Module R M] [IsScalarTower F R M]
        [FiniteDimensional F M],
        ∃ (n : ℕ) (_ : n ≤ Module.finrank F M) (s : Fin n → Fin k),
          Nonempty (M ≃ₗ[R] ∀ i, S (s i))

theorem semisimpleModuleFiniteTypes : SemisimpleModuleFiniteTypesStatement.{u, v, w} := by
  classical
  intro F _ R _ _ _
  obtain ⟨k, S, e, hS⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp R R
  let eR := e.trans DFinsupp.linearEquivFunOnFintype
  refine ⟨k, S, hS, fun M _ _ _ _ _ => ?_⟩
  have : Module.Finite R M := Module.Finite.of_restrictScalars_finite F R M
  obtain ⟨n, P, f, hP⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp R M
  let fM := f.trans DFinsupp.linearEquivFunOnFintype
  have (i : Fin n) : FiniteDimensional F (P i) :=
    Module.Finite.of_injective ((P i).subtype.restrictScalars F) (P i).subtype_injective
  have hDim : n ≤ Module.finrank F M := by
    rw [(fM.restrictScalars F).finrank_eq, Module.finrank_pi_fintype]
    have hOne (i : Fin n) : 1 ≤ Module.finrank F (P i) := by
      have := hP i
      have : Nontrivial (P i) := IsSimpleModule.nontrivial R (P i)
      exact Module.finrank_pos
    simpa using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hOne i)
  have hChoice (i : Fin n) : ∃ j : Fin k, Nonempty (P i ≃ₗ[R] S j) := by
    have := hP i
    obtain ⟨J, ⟨a⟩⟩ := IsSemisimpleRing.exists_linearEquiv_ideal_of_isSimpleModule R (P i)
    let b := eR.toLinearMap.comp (J.subtype.comp a.toLinearMap)
    have hb : Injective b := eR.injective.comp (J.subtype_injective.comp a.injective)
    have hProj : ∃ j : Fin k, (LinearMap.proj j).comp b ≠ 0 := by
      by_contra! hz
      have : Nontrivial (P i) := IsSimpleModule.nontrivial R (P i)
      obtain ⟨x, hx⟩ := exists_ne (0 : P i)
      apply hx (hb ?_)
      funext j
      exact LinearMap.congr_fun (hz j) x |>.trans (congrFun (map_zero b).symm j)
    obtain ⟨j, hj⟩ := hProj
    have := hS j
    exact ⟨j, ⟨LinearEquiv.ofBijective _ (LinearMap.bijective_of_ne_zero hj)⟩⟩
  choose s hs using hChoice
  exact ⟨n, hDim, s, ⟨fM.trans (LinearEquiv.piCongrRight fun i => (hs i).some)⟩⟩

end Langlands.Algebra
