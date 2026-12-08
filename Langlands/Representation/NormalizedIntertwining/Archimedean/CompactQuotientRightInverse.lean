import Langlands.Representation.CompactMaschke
import Langlands.Representation.Archimedean.GKModuleDensity
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# A right inverse on each finite-dimensional compact multiplicity space

Cramer's rule gives an entire numerator and a determinant nonzero at the
chosen parameter. Compact equivariance lets the argument take place on a
finite-dimensional space of intertwiners for each compact-finite vector.
-/

noncomputable section

open scoped BigOperators Matrix
open Langlands.Archimedean

namespace Langlands.NormalizedIntertwining.Archimedean

section FiniteDimensional

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private theorem differentiable_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : X → Matrix ι ι ℂ}
    (hM : ∀ i j, Differentiable ℂ (fun t => M t i j)) :
    Differentiable ℂ (fun t => (M t).det) := by
  simp only [Matrix.det_apply']
  apply Differentiable.fun_sum
  intro σ _
  apply Differentiable.const_mul
  intro t
  exact (HasFDerivAt.finsetProd (u := Finset.univ) (g := fun i y => M y (σ i) i)
    (fun i _ => (hM (σ i) i t).hasFDerivAt)).differentiableAt

/-- For a surjection at `s` to a finite-dimensional space, every fixed target
vector has a lift after multiplication by an entire scalar nonzero at `s`.
The lift is a finite sum of fixed source vectors with entire coefficients. -/
theorem exists_entire_lift_smul_of_surjective_at
    {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (A : X → U →ₗ[ℂ] V)
    (hA : ∀ u (ℓ : V →ₗ[ℂ] ℂ), Differentiable ℂ (fun t => ℓ (A t u)))
    {s : X} (hs : Function.Surjective (A s)) (v : V) :
    ∃ (n : ℕ) (u : Fin n → U) (c : Fin n → X → ℂ) (d : X → ℂ),
      (∀ j, Differentiable ℂ (c j)) ∧ Differentiable ℂ d ∧ d s ≠ 0 ∧
      ∀ t, d t • v = ∑ j, c j t • A t (u j) := by
  classical
  let n := Module.finrank ℂ V
  let b := Module.finBasis ℂ V
  choose u hu using fun j : Fin n => hs (b j)
  let M (t : X) : Matrix (Fin n) (Fin n) ℂ := fun i j => b.repr (A t (u j)) i
  have hM (i j : Fin n) : Differentiable ℂ (fun t => M t i j) := hA (u j) (b.coord i)
  have hMs : M s = 1 := by
    ext i j
    simp [M, hu, Matrix.one_apply, Finsupp.single_apply, eq_comm]
  let v' := b.equivFun v
  let c (j : Fin n) (t : X) := (M t).cramer v' j
  have hc (j : Fin n) : Differentiable ℂ (c j) := by
    simp only [c, Matrix.cramer_apply]
    apply differentiable_det
    intro i k
    by_cases hkj : k = j
    · subst k
      simp
    · simpa [Matrix.updateCol_apply, hkj] using hM i k
  refine ⟨n, u, c, fun t => (M t).det, hc, differentiable_det hM, by simp [hMs], fun t => ?_⟩
  apply b.equivFun.injective
  change b.equivFun ((M t).det • v) = b.equivFun (∑ j, c j t • A t (u j))
  rw [map_smul, map_sum]
  have heq := (Matrix.mulVec_cramer (M t) v').symm
  convert heq using 1
  funext i
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, v', M, c,
    Module.Basis.equivFun_apply, smul_eq_mul, mul_comm]

end FiniteDimensional

section Compact

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
variable {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

private def postcompIntertwiners (ρ : Representation ℂ K U) (σ : Representation ℂ K V)
    {d : ℕ} (τ : K →* Matrix (Fin d) (Fin d) ℂ) (A : U →ₗ[ℂ] V)
    (hA : ∀ k u, A (ρ k u) = σ k (A u)) :
    gkIntertwiners ρ d τ →ₗ[ℂ] gkIntertwiners σ d τ where
  toFun T := ⟨A.comp T.val, fun k x => by
    change A (T.val (τ k *ᵥ x)) = σ k (A (T.val x))
    rw [T.property k x, hA]⟩
  map_add' T S := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    exact A.map_add (T.val x) (S.val x)
  map_smul' c T := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    exact A.map_smul c (T.val x)

omit [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] in
private theorem differentiable_postcompIntertwiners
    (ρ : Representation ℂ K U) (σ : Representation ℂ K V)
    {d : ℕ} (τ : K →* Matrix (Fin d) (Fin d) ℂ) (A : X → U →ₗ[ℂ] V)
    (hA : ∀ u (ℓ : V →ₗ[ℂ] ℂ), Differentiable ℂ (fun t => ℓ (A t u)))
    (hAK : ∀ t k u, A t (ρ k u) = σ k (A t u))
    (T : gkIntertwiners ρ d τ) (ℓ : gkIntertwiners σ d τ →ₗ[ℂ] ℂ) :
    Differentiable ℂ (fun t => ℓ (postcompIntertwiners ρ σ τ (A t) (hAK t) T)) := by
  obtain ⟨ℓ', hℓ'⟩ := LinearMap.exists_extend ℓ
  let e (j : Fin d) : V →ₗ[ℂ] ((Fin d → ℂ) →ₗ[ℂ] V) :=
    { toFun := fun v => (LinearMap.proj j : (Fin d → ℂ) →ₗ[ℂ] ℂ).smulRight v
      map_add' := fun v w => LinearMap.ext fun x => smul_add (x j) v w
      map_smul' := fun c v => LinearMap.ext fun x => smul_comm (x j) c v }
  have hexp (t : X) :
      (A t).comp T.val = ∑ j, e j (A t (T.val (Pi.single j 1))) := by
    apply LinearMap.ext
    intro x
    change A t (T.val x) = _
    conv_lhs => rw [← Finset.univ_sum_single x]
    simp only [map_sum, LinearMap.sum_apply, e, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.smulRight_apply, LinearMap.proj_apply]
    congr 1
    ext j
    rw [show Pi.single j (x j) = x j • (Pi.single j 1 : Fin d → ℂ) by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]]
    simp
  have h (t : X) : ℓ (postcompIntertwiners ρ σ τ (A t) (hAK t) T) =
      ∑ j, (ℓ'.comp (e j)) (A t (T.val (Pi.single j 1))) := by
    rw [← hℓ']
    change ℓ' ((A t).comp T.val) = _
    rw [hexp, map_sum]
    rfl
  simp_rw [h]
  exact Differentiable.fun_sum fun j _ => hA (T.val (Pi.single j 1)) (ℓ'.comp (e j))

/-- A weakly entire compact-equivariant family, surjective at `s`, lifts each
target vector after multiplication by an entire scalar nonzero at `s` when
the target is admissible. -/
theorem exists_entire_lift_smul_of_compact_surjective_at
    (ρ : Representation ℂ K U) (σ : Representation ℂ K V)
    (hUfin : ∀ u : U, ∃ E : Submodule ℂ U, FiniteDimensional ℂ E ∧ u ∈ E ∧
      ∀ k, ∀ w ∈ E, ρ k w ∈ E)
    (hUcont : ∀ (ℓ : U →ₗ[ℂ] ℂ) u, Continuous fun k => ℓ (ρ k u))
    (hVfin : ∀ v : V, ∃ E : Submodule ℂ V, FiniteDimensional ℂ E ∧ v ∈ E ∧
      ∀ k, ∀ w ∈ E, σ k w ∈ E)
    (hVcont : ∀ (ℓ : V →ₗ[ℂ] ℂ) v, Continuous fun k => ℓ (σ k v))
    (hVad : IsAdmissibleGKModule σ)
    (A : X → U →ₗ[ℂ] V)
    (hA : ∀ u (ℓ : V →ₗ[ℂ] ℂ), Differentiable ℂ (fun t => ℓ (A t u)))
    (hAK : ∀ t k u, A t (ρ k u) = σ k (A t u))
    {s : X} (hs : Function.Surjective (A s)) (v : V) :
    ∃ (n : ℕ) (u : Fin n → U) (c : Fin n → X → ℂ) (d : X → ℂ),
      (∀ j, Differentiable ℂ (c j)) ∧ Differentiable ℂ d ∧ d s ≠ 0 ∧
      ∀ t, d t • v = ∑ j, c j t • A t (u j) := by
  obtain ⟨F, hFfin, hvF, hF⟩ := hVfin v
  let b := Module.finBasis ℂ F
  let τ := GKModuleDensity.matrixRep F hF b
  have hτ : Continuous τ := GKModuleDensity.continuous_matrixRep F hF b (fun w ℓ => hVcont ℓ w)
  let hFinite := hVad (Module.finrank ℂ F) τ hτ
  let Ψ (t : X) := postcompIntertwiners ρ σ τ (A t) (hAK t)
  have hΨ : Function.Surjective (Ψ s) := by
    intro T
    obtain ⟨S, hS, hST⟩ := Langlands.CompactMaschke.exists_lift_intertwiner ρ σ
      hUfin hUcont (A s) (hAK s) τ T.val T.property (fun x => hs (T.val x))
    exact ⟨⟨S, hS⟩, Subtype.ext hST⟩
  let T : gkIntertwiners σ (Module.finrank ℂ F) τ :=
    ⟨GKModuleDensity.inclusion F b, GKModuleDensity.inclusion_mem F hF b⟩
  obtain ⟨n, S, c, d, hc, hd, hds, h⟩ := exists_entire_lift_smul_of_surjective_at Ψ
    (differentiable_postcompIntertwiners ρ σ τ A hA hAK) hΨ T
  let x := b.equivFun ⟨v, hvF⟩
  have hTx : T.val x = v := by
    simp [T, x, GKModuleDensity.inclusion]
  refine ⟨n, fun j => (S j).val x, c, d, hc, hd, hds, fun t => ?_⟩
  let ev : gkIntertwiners σ (Module.finrank ℂ F) τ →ₗ[ℂ] V :=
    (LinearMap.applyₗ (R := ℂ) x).comp (gkIntertwiners σ (Module.finrank ℂ F) τ).subtype
  have heq := congrArg ev (h t)
  rw [map_smul, map_sum] at heq
  simp only [map_smul] at heq
  change d t • T.val x = ∑ j, c j t • A t ((S j).val x) at heq
  exact hTx ▸ heq

end Compact

end Langlands.NormalizedIntertwining.Archimedean
