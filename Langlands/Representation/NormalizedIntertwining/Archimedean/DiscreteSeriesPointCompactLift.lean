import Langlands.Representation.Archimedean.GKModuleDensity
import Langlands.Representation.CompactMaschke
import Langlands.Representation.FiniteVectors
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RepresentationTheory.Coinduced

/-!
# Lifting finite compact slices

For an equivariant map of coefficient modules, a right-finite covariant function
whose values belong to the coefficient range has a right-finite covariant lift.
The lift is obtained by applying compact Maschke to evaluation at the identity
on the finite-dimensional orbit module of the function.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Matrix

universe uH uK uU uV

/-- Pointwise lifts of a right-finite function with compact Levi covariance
can be chosen by applying a linear map to its original orbit. -/
def CompactFiniteCoinductionLiftStatement : Prop :=
  ∀ {H : Type uH} {K : Type uK} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [Group K] (ι : H →* K)
    {U : Type uU} {V : Type uV} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    {κ : Representation ℂ H U} {κ' : Representation ℂ H V} (q : κ.IntertwiningMap κ'),
    (∀ x : U, FiniteDimensional ℂ (FiniteVectors.orbitSpan κ x)) →
    (∀ (ℓ : U →ₗ[ℂ] ℂ) (x : U), Continuous fun h => ℓ (κ h x)) →
    ∀ (f : κ'.coindV ι), FiniteDimensional ℂ (FiniteVectors.orbitSpan (κ'.coind ι) f) →
    (∀ k : K, f.val k ∈ LinearMap.range q.toLinearMap) →
    ∃ g : κ.coindV ι, Representation.coindMap ι q g = f ∧
      FiniteDimensional ℂ (FiniteVectors.orbitSpan (κ.coind ι) g) ∧
      ∃ L : FiniteVectors.orbitSpan (κ'.coind ι) f →ₗ[ℂ] U,
        ∀ k : K, g.val k =
          L ⟨κ'.coind ι k f, FiniteVectors.action_mem_orbitSpan (κ'.coind ι) k f⟩

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem compactFiniteCoinductionLift : CompactFiniteCoinductionLiftStatement.{uH, uK, uU, uV} := by
  classical
  intro H K _ _ _ _ _ ι U V _ _ _ _ κ κ' q hfin hweak f hf hpoint
  let T := FiniteVectors.orbitSubrepresentation (κ'.coind ι) f
  have : FiniteDimensional ℂ T.toSubmodule := hf
  have : Module.Free ℂ T.toSubmodule := Module.Free.of_divisionRing ℂ T.toSubmodule
  let b := Module.finBasis ℂ T.toSubmodule
  let τ := GKModuleDensity.matrixRep T.toSubmodule T.apply_mem_toSubmodule b
  let j := GKModuleDensity.inclusion T.toSubmodule b
  let ev : κ'.coindV ι →ₗ[ℂ] V := LinearMap.proj 1 ∘ₗ (κ'.coindV ι).subtype
  have hev (h : H) (v : κ'.coindV ι) : ev (κ'.coind ι (ι h) v) = κ' h (ev v) := by
    change v.val (1 * ι h) = κ' h (v.val 1)
    simpa using v.property h 1
  have hspan (v : κ'.coindV ι) (hv : v ∈ T.toSubmodule) :
      ev v ∈ LinearMap.range q.toLinearMap := by
    change v ∈ FiniteVectors.orbitSpan (κ'.coind ι) f at hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨k, rfl⟩ := hv
      change f.val (1 * k) ∈ LinearMap.range q.toLinearMap
      exact hpoint _
    | zero => simp
    | add v w _ _ hv hw => simpa only [map_add] using Submodule.add_mem _ hv hw
    | smul a v _ hv => simpa only [map_smul] using Submodule.smul_mem _ a hv
  have hτ (k : K) (x) : j (τ k *ᵥ x) = κ'.coind ι k (j x) :=
    GKModuleDensity.inclusion_mem T.toSubmodule T.apply_mem_toSubmodule b k x
  obtain ⟨L, hL, hqL⟩ := CompactMaschke.exists_lift_intertwiner κ κ'
    (fun u => ⟨_, hfin u, FiniteVectors.self_mem_orbitSpan κ u,
      (FiniteVectors.orbitSubrepresentation κ u).apply_mem_toSubmodule⟩)
    hweak q.toLinearMap q.isIntertwining
    (τ.comp ι) (ev ∘ₗ j)
    (fun h x => by
      change ev (j (τ (ι h) *ᵥ x)) = κ' h (ev (j x))
      rw [hτ, hev])
    (fun x => hspan (j x) (b.equivFun.symm x).property)
  let lift : (Fin (Module.finrank ℂ T.toSubmodule) → ℂ) →ₗ[ℂ] κ.coindV ι :=
    (LinearMap.pi fun k : K => L ∘ₗ (τ k).mulVecLin).codRestrict _ fun x => by
      intro h k
      change L (τ (ι h * k) *ᵥ x) = κ h (L (τ k *ᵥ x))
      rw [map_mul, ← Matrix.mulVec_mulVec]
      exact hL h (τ k *ᵥ x)
  have htranslate (k : K) (x) : κ.coind ι k (lift x) = lift (τ k *ᵥ x) := by
    apply Subtype.ext
    funext a
    change L (τ (a * k) *ᵥ x) = L (τ a *ᵥ τ k *ᵥ x)
    rw [map_mul, Matrix.mulVec_mulVec]
  let x := b.equivFun ⟨f, FiniteVectors.self_mem_orbitSpan (κ'.coind ι) f⟩
  have hj : j x = f := by simp [j, x, GKModuleDensity.inclusion]
  refine ⟨lift x, ?_, ?_, L ∘ₗ b.equivFun.toLinearMap, ?_⟩
  · apply Subtype.ext
    funext k
    change q.toLinearMap (L (τ k *ᵥ x)) = f.val k
    have h := LinearMap.congr_fun hqL (τ k *ᵥ x)
    change q.toLinearMap (L (τ k *ᵥ x)) = ev (j (τ k *ᵥ x)) at h
    rw [h, hτ, hj]
    change f.val (1 * k) = f.val k
    rw [one_mul]
  · apply Submodule.finiteDimensional_of_le (S₂ := LinearMap.range lift)
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact ⟨τ k *ᵥ x, (htranslate k x).symm⟩
  · intro k
    change L (τ k *ᵥ x) = L (b.equivFun ⟨κ'.coind ι k f,
      FiniteVectors.action_mem_orbitSpan (κ'.coind ι) k f⟩)
    congr 1
    apply b.equivFun.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    apply Subtype.ext
    exact (hτ k x).trans (congrArg (κ'.coind ι k) hj)

end Langlands.NormalizedIntertwining.Archimedean
