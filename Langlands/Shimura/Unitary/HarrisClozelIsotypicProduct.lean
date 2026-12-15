import Langlands.Shimura.Unitary.HarrisClozelHilbertProductTrace
import Langlands.Representation.Archimedean.HilbertIntertwinerEvaluation
import Langlands.Representation.Archimedean.UnitaryCommutant

/-! # Multiplicity spaces of isotypic unitary representations -/

noncomputable section

open Langlands.Archimedean

namespace Langlands.Shimura.HarrisClozel

variable {G : Type} [Group G] {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The second factor parametrizes all bounded intertwiners, with evaluation as tensor map. -/
structure IsotypicProduct (σ : G →* (H →L[ℂ] H)) (π : G →* (E →L[ℂ] E))
    (M : Type) [NormedAddCommGroup M] [InnerProductSpace ℂ M] extends HilbertProduct H M E where
  v : H
  unit : inner ℂ v v = 1
  act : ∀ g x r, π g (J x r) = J (σ g x) r
  full : ∀ T : boundedIntertwiners σ π, ∃ r, ∀ x, T.val x = J x r

namespace IsotypicProduct

/-- Construct the multiplicity space by evaluation at a unit vector. -/
theorem exists_product [CompleteSpace H] [CompleteSpace E]
    (σ : G →* (H →L[ℂ] H)) (π : G →* (E →L[ℂ] E))
    (hσ : ∀ g x y, inner ℂ (σ g x) (σ g y) = inner ℂ x y)
    (hπ : ∀ g x y, inner ℂ (π g x) (π g y) = inner ℂ x y)
    (hirr : IsTopologicallyIrreducible σ)
    (ht : (Submodule.span ℂ {z : E | ∃ (T : boundedIntertwiners σ π) (x : H),
      z = T.val x}).topologicalClosure = ⊤) :
    ∃ (R : Submodule ℂ E), CompleteSpace R ∧ Nonempty (IsotypicProduct σ π R) := by
  let M := boundedIntertwiners σ π
  let : Nontrivial H := hirr.1
  obtain ⟨v, hv⟩ := exists_norm_eq H (zero_le_one : (0 : ℝ) ≤ 1)
  have hvv : inner ℂ v v = 1 := by rw [inner_self_eq_norm_sq_to_K, hv]; simp
  have hSchur (D : boundedIntertwiners σ σ) : ∃ c : ℂ, D.val = c • ContinuousLinearMap.id ℂ H :=
    exists_eq_scalar_of_unitary_commute σ hσ hirr D.val
      (fun g => ContinuousLinearMap.ext fun x => D.property g x)
  let I := boundedIntertwinerEvaluationIsometry σ π hσ hπ hSchur v hv
  let R := LinearMap.range I.toLinearMap
  let : CompleteSpace M := (isClosed_boundedIntertwiners σ π).completeSpace_coe
  let e : M ≃ₗᵢ[ℂ] R := I.equivRange
  let J : H →L[ℂ] R →L[ℂ] E := (M.subtypeL.comp
    e.symm.toContinuousLinearEquiv.toContinuousLinearMap).flip
  have hJ (x : H) (r : R) : J x r = (e.symm r).val x := rfl
  have hJv (r : R) : J v r = (r : E) := congrArg Subtype.val (e.apply_symm_apply r)
  have he (T : M) (x : H) : T.val x = J x (e T) := by rw [hJ, e.symm_apply_apply]
  refine ⟨R, I.isometry.isUniformInducing.isComplete_range.completeSpace_coe,
    ⟨⟨⟨J, ?_, ?_⟩, v, hvv, fun g x r => ((e.symm r).property g x).symm, fun T => ⟨e T, he T⟩⟩⟩⟩
  · intro x r y s
    let D := e.symm r
    let T := e.symm s
    have hD := adjoint_mem_boundedIntertwiners σ π hσ hπ D
    let Z : boundedIntertwiners σ σ := ⟨D.val.adjoint.comp T.val, fun g z => by
      change D.val.adjoint (T.val (σ g z)) = σ g (D.val.adjoint (T.val z))
      rw [T.property]
      exact hD g _⟩
    obtain ⟨c, hc⟩ := hSchur Z
    have hgram (a b : H) : inner ℂ (J a r) (J b s) = c * inner ℂ a b := by
      change inner ℂ (D.val a) (T.val b) = _
      rw [← D.val.adjoint_inner_right]
      change inner ℂ a (Z.val b) = _
      rw [hc, smul_apply, ContinuousLinearMap.id_apply, inner_smul_right]
    have h := hgram v v
    rw [hJv, hJv, hvv, mul_one] at h
    rw [hgram, show inner ℂ r s = c from h, mul_comm]
  · apply top_unique
    rw [← ht]
    exact Submodule.topologicalClosure_mono (Submodule.span_mono (by
      rintro _ ⟨T, x, rfl⟩
      exact ⟨x, e T, he T x⟩))

variable {σ : G →* (H →L[ℂ] H)} {π : G →* (E →L[ℂ] E)}
  {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M] [CompleteSpace M] [CompleteSpace E]
  (P : IsotypicProduct σ π M)

theorem extract (x y : H) (r : M) : (P.J x).adjoint (P.J y r) = inner ℂ x y • r := by
  apply ext_inner_left ℂ
  intro s
  rw [ContinuousLinearMap.adjoint_inner_right, P.pairing, inner_smul_right]

theorem retract (r : M) : (P.J P.v).adjoint (P.J P.v r) = r := by
  rw [P.extract, P.unit, one_smul]

/-- Extract the operator on the multiplicity factor for an operator acting by `U`
on the irreducible factor. -/
def residual (U : H ≃ₗᵢ[ℂ] H) (Y : E →L[ℂ] E) : M →L[ℂ] M :=
  (P.J P.v).adjoint.comp (Y.comp (P.J (U.symm P.v)))

theorem residual_apply (U : H ≃ₗᵢ[ℂ] H) (Y : E →L[ℂ] E)
    (θ : G → G) (ht : Function.Surjective θ)
    (hu : ∀ g x, U (σ g x) = σ (θ g) (U x))
    (hy : ∀ g z, Y (π g z) = π (θ g) (Y z)) (x : H) (r : M) :
    Y (P.J x r) = P.J (U x) (P.residual U Y r) := by
  let T : boundedIntertwiners σ π := ⟨Y.comp ((P.J.flip r).comp
    U.symm.toContinuousLinearEquiv.toContinuousLinearMap), by
      intro g z
      obtain ⟨a, rfl⟩ := ht g
      change Y (P.J (U.symm (σ (θ a) z)) r) = π (θ a) (Y (P.J (U.symm z) r))
      have he : U.symm (σ (θ a) z) = σ a (U.symm z) := by
        apply U.injective
        rw [hu, U.apply_symm_apply, U.apply_symm_apply]
      rw [he, ← P.act, hy]⟩
  obtain ⟨s, hs⟩ := P.full T
  change Y (P.J x r) = P.J (U x) ((P.J P.v).adjoint (T.val P.v))
  rw [hs, P.retract, ← hs]
  change _ = Y (P.J (U.symm (U x)) r)
  rw [U.symm_apply_apply]

/-- Compression at the chosen unit vector. -/
def compress (Y : E →L[ℂ] E) : M →L[ℂ] M := P.residual (.refl ℂ H) Y

theorem compress_apply (Y : E →L[ℂ] E) (hy : ∀ g, Commute Y (π g)) (x : H) (r : M) :
    Y (P.J x r) = P.J x (P.compress Y r) :=
  P.residual_apply (.refl ℂ H) Y id Function.surjective_id (fun _ _ => rfl)
    (fun g z => DFunLike.congr_fun (hy g).eq z) x r

end IsotypicProduct
end Langlands.Shimura.HarrisClozel
