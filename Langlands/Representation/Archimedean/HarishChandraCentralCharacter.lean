import Langlands.Representation.Archimedean.GKModule
import Langlands.Representation.Archimedean.HarishChandraPair
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! # Central characters and relative cohomology -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L V : Type*} [Group K] [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] (P : HarishChandraPair K L)
  {ρ : Representation ℂ K V} {π : L →ₗ⁅ℂ⁆ Module.End ℂ V}

section CentralCharacter

variable [TopologicalSpace K] (hρ : P.IsGKModule ρ π) (hi : IsIrreducibleGKModule ρ π)

include hρ hi in
/-- A central element acting trivially by adjoint action acts by a scalar on an irreducible
Harish-Chandra module. The finite orbit span of a nonzero vector supplies an eigenvector. -/
theorem exists_scalar_of_central {k : K} (hk : ∀ j : K, Commute k j)
    (had : ∀ x : L, P.ad k x = x) : ∃ c : ℂ, ∀ v : V, ρ k v = c • v := by
  let := hi.1
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let S := FiniteVectors.orbitSubrepresentation ρ v
  let : Module.Finite ℂ S.toSubmodule := hρ.1 v
  let : Nontrivial S.toSubmodule := nontrivial_of_ne
    (⟨v, FiniteVectors.self_mem_orbitSpan ρ v⟩ : S.toSubmodule) 0
    (fun h => hv (congrArg Subtype.val h))
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (S.toRepresentation k)
  obtain ⟨w, hw⟩ := hc.exists_hasEigenvector
  let E := Module.End.eigenspace (ρ k) c
  have hwE : w.1 ∈ E := Module.End.mem_eigenspace_iff.mpr (congrArg Subtype.val hw.apply_eq_smul)
  have hE : E = ⊤ := by
    refine (hi.2 E ?_ ?_).resolve_left ?_
    · intro j y hy
      change y ∈ Module.End.eigenspace (ρ k) c at hy
      have h := Module.End.mem_eigenspace_iff.mp hy
      have hcomm : ρ k * ρ j = ρ j * ρ k := by
        rw [← map_mul, ← map_mul, (hk j).eq]
      apply Module.End.mem_eigenspace_iff.mpr
      calc
        ρ k (ρ j y) = ρ j (ρ k y) := LinearMap.congr_fun hcomm y
        _ = c • ρ j y := by rw [h, map_smul]
    · intro x y hy
      change y ∈ Module.End.eigenspace (ρ k) c at hy
      apply Module.End.mem_eigenspace_iff.mpr
      rw [hρ.2.2.2 k x y, had x, Module.End.mem_eigenspace_iff.mp hy, map_smul]
    · intro h
      rw [h, Submodule.mem_bot] at hwE
      exact hw.2 (Subtype.ext hwE)
  refine ⟨c, fun y => Module.End.mem_eigenspace_iff.mp ?_⟩
  change y ∈ E
  rw [hE]
  exact Submodule.mem_top

include hρ hi in
/-- A central group action with trivial adjoint action has a scalar character on the module. -/
theorem exists_central_character {Z : Type*} [Group Z] (z : Z →* K)
    (hz : ∀ a j, Commute (z a) j) (had : ∀ a x, P.ad (z a) x = x) :
    ∃ χ : Z →* ℂˣ, ∀ a v, ρ (z a) v = (χ a : ℂ) • v := by
  classical
  let c : Z → ℂ := fun a => (P.exists_scalar_of_central hρ hi (hz a) (had a)).choose
  have hc (a : Z) (v : V) : ρ (z a) v = c a • v :=
    (P.exists_scalar_of_central hρ hi (hz a) (had a)).choose_spec v
  let := hi.1
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hne (a : Z) : c a ≠ 0 := by
    intro h
    have he : ρ (z a) v = 0 := by rw [hc, h, zero_smul]
    apply hv
    calc
      v = ρ (z a)⁻¹ (ρ (z a) v) := by
        change v = (ρ (z a)⁻¹ * ρ (z a)) v
        rw [← map_mul, inv_mul_cancel, map_one]
        rfl
      _ = 0 := by rw [he, map_zero]
  refine ⟨{ toFun := fun a => Units.mk0 (c a) (hne a)
            map_one' := Units.ext ?_
            map_mul' := fun a b => Units.ext ?_ }, hc⟩
  · change c 1 = 1
    apply smul_left_injective ℂ hv
    change c 1 • v = (1 : ℂ) • v
    rw [← hc 1, map_one, map_one, one_smul]
    rfl
  · change c (a * b) = c a * c b
    apply smul_left_injective ℂ hv
    change c (a * b) • v = (c a * c b) • v
    rw [← hc (a * b), map_mul, map_mul, Module.End.mul_apply, hc b v, map_smul, hc a v,
      smul_smul, mul_comm (c a) (c b)]

variable {Z : Type*} [Group Z] (z : Z →* K)
  (hz : ∀ a j, Commute (z a) j) (had : ∀ a x, P.ad (z a) x = x)

/-- The scalar character of the irreducible module on the given central group. -/
def centralCharacter : Z →* ℂˣ :=
  (P.exists_central_character hρ hi z hz had).choose

theorem centralCharacter_smul (a : Z) (v : V) :
    ρ (z a) v = (P.centralCharacter hρ hi z hz had a : ℂ) • v :=
  (P.exists_central_character hρ hi z hz had).choose_spec a v

end CentralCharacter

variable {E : Type*} [AddCommGroup E] [Module ℂ E]
  {σ : Representation ℂ K E} {τ : L →ₗ⁅ℂ⁆ Module.End ℂ E}

/-- A central element acting trivially on the Lie algebra kills all relative cochains with a
nontrivial total scalar. Thus two unequal inverse central characters cannot contribute. -/
theorem subsingleton_tensorCohomology_of_central_mismatch {k : K} {c d : ℂ}
    (had : ∀ x : L, P.ad k x = x) (hρ : ∀ v, ρ k v = c • v)
    (hσ : ∀ e, σ k e = d • e) (hcd : c * d ≠ 1) (q : ℕ) :
    Subsingleton (P.tensorCohomology ρ π σ τ q) := by
  have htotal : (ρ.tprod σ) k = (c * d) • LinearMap.id := by
    apply TensorProduct.ext'
    intro v e
    rw [Representation.tprod_apply, TensorProduct.map_tmul, hρ, hσ,
      TensorProduct.smul_tmul_smul, LinearMap.smul_apply, LinearMap.id_apply]
  have hzero (y : P.cocycles (ρ.tprod σ) (lieTensorRepresentation π τ) q) : y = 0 := by
    apply Subtype.ext
    apply AlternatingMap.ext
    intro x
    have h := y.2.1.2 k x
    simp only [had, htotal, LinearMap.smul_apply, LinearMap.id_apply] at h
    by_contra hn
    exact hcd (smul_left_injective ℂ hn (h.symm.trans (one_smul ℂ (y.1 x)).symm))
  refine ⟨fun a b => ?_⟩
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨y', rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rw [hzero y, hzero y']

end Langlands.Archimedean.HarishChandraPair
