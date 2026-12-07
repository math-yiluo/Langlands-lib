import Langlands.Automorphic.CuspidalAdmissible.FixedMultiplicity
import Langlands.Representation.Archimedean.CompactWeightedOrbit
import Langlands.Representation.KFiniteDual
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap

/-!
# Monic annihilation of compact-finite vectors in an invariant subspace

Let `π` be a continuous representation of a topological group `G` on a normed complex space
`E`, admissible for a subgroup `K`, and let `W` be a `K`-stable subspace. Every operator `Ω` on
`W` commuting with the `K`-action annihilates each `K`-finite vector of `W` by a monic
polynomial: the intertwiners from the representation of `K` on the orbit span into `W` form a
finite-dimensional space on which postcomposition by `Ω` acts. See
`SubmoduleCompactPolynomialAnnihilation.md`.
-/

noncomputable section

open scoped Matrix

set_option autoImplicit false

namespace Langlands.Archimedean

variable {G : Type*} [Group G] [TopologicalSpace G]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (π : G →* (E →L[ℂ] E)) (K : Subgroup G)

/-- The `K`-intertwiners from `τ` to `π` with values in the `K`-stable subspace `W`, as linear
maps into `W`. -/
def intertwinersIntoSubmodule (W : Submodule ℂ E) (d : ℕ) (τ : K →* Matrix (Fin d) (Fin d) ℂ) :
    Submodule ℂ ((Fin d → ℂ) →ₗ[ℂ] W) where
  carrier := {T | ∀ (k : K) (x : Fin d → ℂ), (T (τ k *ᵥ x) : E) = π (k : G) (T x : E)}
  zero_mem' := by
    intro k x
    simp
  add_mem' {S T} hS hT := by
    intro k x
    simp [hS k x, hT k x]
  smul_mem' c T hT := by
    intro k x
    simp [hT k x]

/-- Intertwiners into `W` are intertwiners into `E`, so admissibility makes them
finite-dimensional. -/
theorem finiteDimensional_intertwinersIntoSubmodule (hadm : IsAdmissible π K)
    (W : Submodule ℂ E) (d : ℕ) (τ : K →* Matrix (Fin d) (Fin d) ℂ) (hτ : Continuous τ) :
    FiniteDimensional ℂ (intertwinersIntoSubmodule π K W d τ) := by
  let : FiniteDimensional ℂ (intertwiners π K d τ) := hadm d τ hτ
  let Φ : intertwinersIntoSubmodule π K W d τ →ₗ[ℂ] intertwiners π K d τ :=
    { toFun := fun T => ⟨W.subtype.comp T.val, fun k x => T.2 k x⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hΦ : Function.Injective Φ := by
    intro S T h
    apply Subtype.ext
    refine LinearMap.ext fun x => ?_
    apply Subtype.ext
    exact LinearMap.congr_fun (congrArg Subtype.val h) x
  exact Module.Finite.of_injective Φ hΦ

/-- **Monic annihilation in an invariant subspace.** If `π` is continuous and admissible for
`K`, `W` is `K`-stable and `Ω` is an operator on `W` commuting with `K`, then every `K`-finite
vector of `W` is annihilated by a monic polynomial in `Ω`. -/
theorem exists_monic_aeval_eq_zero_of_isFiniteVector_submodule
    (hπ : IsContinuousRepresentation π) (hadm : IsAdmissible π K) (W : Submodule ℂ E)
    (hWK : ∀ (k : K), ∀ w ∈ W, π (k : G) w ∈ W) (Ω : Module.End ℂ W)
    (hΩ : ∀ (k : K) (w : W), (Ω ⟨π (k : G) w, hWK k w w.2⟩ : E) = π (k : G) (Ω w : E))
    {w : W} (hw : FiniteVectors.IsFiniteVector (normCompactRepresentation K π) (w : E)) :
    ∃ p : Polynomial ℂ, p.Monic ∧ Polynomial.aeval Ω p w = 0 := by
  let ρ := normCompactRepresentation K π
  let S := FiniteVectors.orbitSubrepresentation ρ (w : E)
  let : FiniteDimensional ℂ S.toSubmodule := hw
  let d := Module.finrank ℂ S.toSubmodule
  let b := Module.finBasis ℂ S.toSubmodule
  let τ := Langlands.KFiniteDual.subMatrix S
  have hτ : Continuous τ := by
    refine continuous_matrix fun i l => ?_
    have h : Continuous (fun k : K => S.toRepresentation k (b l)) := by
      have h' : Continuous (fun k : K => π (k : G) (b l : E)) :=
        hπ.comp (continuous_subtype_val.prodMk continuous_const)
      exact h'.subtype_mk _
    exact ((b.coord i).toContinuousLinearMap.continuous.comp h).congr
      (fun k => (Langlands.KFiniteDual.subMatrix_apply S k i l).symm)
  let WK : Subrepresentation ρ :=
    { toSubmodule := W
      apply_mem_toSubmodule := fun k _ hz => hWK k _ hz }
  have hSW : S.toSubmodule ≤ W := FiniteVectors.orbitSpan_le ρ (w : E) WK w.2
  let Q := intertwinersIntoSubmodule π K W d τ
  let : FiniteDimensional ℂ Q := finiteDimensional_intertwinersIntoSubmodule π K hadm W d τ hτ
  let Ωt : Module.End ℂ Q :=
    LinearMap.restrict (LinearMap.llcomp ℂ (Fin d → ℂ) W W Ω) fun T hT => by
      intro k x
      change (Ω (T (τ k *ᵥ x)) : E) = π (k : G) (Ω (T x) : E)
      have hT' : T (τ k *ᵥ x) = ⟨π (k : G) (T x : E), hWK k _ (T x).2⟩ :=
        Subtype.ext (hT k x)
      rw [hT', hΩ]
  obtain ⟨p, hp, hpz⟩ := LinearMap.exists_monic_and_aeval_eq_zero (M := Q) ℂ Ωt
  let T0 : Q := ⟨(Submodule.inclusion hSW).comp b.equivFun.symm.toLinearMap, by
    intro k x
    change ((b.equivFun.symm (τ k *ᵥ x) : S.toSubmodule) : E) =
      π (k : G) ((b.equivFun.symm x : S.toSubmodule) : E)
    rw [← Langlands.KFiniteDual.coordRep_apply, Langlands.KFiniteDual.equivFun_symm_coordRep]
    rfl⟩
  let vS : S.toSubmodule := ⟨w, FiniteVectors.self_mem_orbitSpan ρ (w : E)⟩
  let ev : Q →ₗ[ℂ] W := (LinearMap.applyₗ (b.equivFun vS)).comp Q.subtype
  have hev : ∀ T, ev (Ωt T) = Ω (ev T) := fun T => rfl
  have key := Langlands.Automorphic.map_aeval_apply Ωt Ω ev hev p T0
  rw [hpz, LinearMap.zero_apply, map_zero] at key
  have hT0 : ev T0 = w := by
    apply Subtype.ext
    change ((b.equivFun.symm (b.equivFun vS) : S.toSubmodule) : E) = w
    rw [LinearEquiv.symm_apply_apply]
  exact ⟨p, hp, by rw [← hT0, ← key]⟩

end Langlands.Archimedean
