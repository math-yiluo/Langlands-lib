import Langlands.Representation.Archimedean.RelativeCohomologyFiniteVectors
import Langlands.Representation.Archimedean.GKModuleFiniteKernelComplements

/-! # Injectivity on relative cohomology from retractions on single cocycles

A coefficient intertwiner `f : V₁ → V₂` induces an injective map on relative cohomology as soon
as every cocycle `c` admits a coefficient intertwiner `r : V₂ → V₁` with `r (f (c x)) = c x`
for all `x`. The retraction may depend on the cocycle. If `f ∘ c = d b`, then `r ∘ b` is a
cochain and `d (r ∘ b) = r ∘ f ∘ c = c`.

The module also records the tensor product of two coefficient intertwiners, and a variant of
`isCompl_orth_of_finite_polynomialKernels` in which only the intersections of the subspace
with the polynomial kernels need to be finite-dimensional.
-/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L V₁ V₂ W₁ W₂ : Type*} [Group K] [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
  (P : HarishChandraPair K L)
  {ρ₁ : Representation ℂ K V₁} {π₁ : L →ₗ⁅ℂ⁆ Module.End ℂ V₁}
  {ρ₂ : Representation ℂ K V₂} {π₂ : L →ₗ⁅ℂ⁆ Module.End ℂ V₂}
  {σ₁ : Representation ℂ K W₁} {τ₁ : L →ₗ⁅ℂ⁆ Module.End ℂ W₁}
  {σ₂ : Representation ℂ K W₂} {τ₂ : L →ₗ⁅ℂ⁆ Module.End ℂ W₂}

/-- The tensor product of two coefficient intertwiners. -/
def tensorMapCoefficientIntertwiners (f : coefficientIntertwiners ρ₁ π₁ ρ₂ π₂)
    (g : coefficientIntertwiners σ₁ τ₁ σ₂ τ₂) :
    coefficientIntertwiners (ρ₁.tprod σ₁) (lieTensorRepresentation π₁ τ₁)
      (ρ₂.tprod σ₂) (lieTensorRepresentation π₂ τ₂) :=
  ⟨TensorProduct.map f.1 g.1, by
    obtain ⟨hfK, hfL⟩ := mem_coefficientIntertwiners.mp f.2
    obtain ⟨hgK, hgL⟩ := mem_coefficientIntertwiners.mp g.2
    refine mem_coefficientIntertwiners.mpr ⟨fun k v => ?_, fun x v => ?_⟩
    · induction v using TensorProduct.inductionOn with
      | tmul a b =>
        simp only [Representation.tprod_apply, TensorProduct.map_tmul, hfK, hgK]
      | add a b ha hb => simp only [map_add, ha, hb]
    · induction v using TensorProduct.inductionOn with
      | tmul a b =>
        simp only [lieTensorRepresentation_tmul, map_add, TensorProduct.map_tmul, hfL, hgL]
      | add a b ha hb => simp only [map_add, ha, hb]⟩

@[simp] theorem tensorMapCoefficientIntertwiners_coe (f : coefficientIntertwiners ρ₁ π₁ ρ₂ π₂)
    (g : coefficientIntertwiners σ₁ τ₁ σ₂ τ₂) :
    (tensorMapCoefficientIntertwiners f g).1 = TensorProduct.map f.1 g.1 :=
  rfl

/-- **Injectivity from retractions on single cocycles.** If every cocycle `c` has a coefficient
intertwiner `r` back with `r (f (c x)) = c x`, then `f` is injective on relative cohomology. -/
theorem cohomologyMap_injective_of_cocycle_retractions
    (f : coefficientIntertwiners ρ₁ π₁ ρ₂ π₂) (q : ℕ)
    (h : ∀ c ∈ P.cocycles ρ₁ π₁ q, ∃ r : coefficientIntertwiners ρ₂ π₂ ρ₁ π₁,
      ∀ x, r.1 (f.1 (c x)) = c x) :
    Function.Injective (P.cohomologyMap f q) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨r, hr⟩ := h c.1 c.2
  have hc : f.1.compAlternatingMap c.1 ∈ P.cocycles ρ₂ π₂ q :=
    ⟨compAlternatingMap_mem_cochains P f q c.2.1, by
      change chevalleyEilenbergDifferential π₂ q (f.1.compAlternatingMap c.1) = 0
      funext x
      rw [chevalleyEilenbergDifferential_compAlternatingMap f q c.1 x]
      have h0 : chevalleyEilenbergDifferential π₁ q c.1 = 0 := c.2.2
      rw [h0]
      exact map_zero _⟩
  rw [cohomologyMap_mk P f q c hc] at ha
  have hmem : (⟨_, hc⟩ : P.cocycles ρ₂ π₂ q) ∈ P.coboundaries ρ₂ π₂ q :=
    (Submodule.Quotient.mk_eq_zero _).mp ha
  rw [Submodule.Quotient.mk_eq_zero]
  cases q with
  | zero =>
    have h0 : (⟨_, hc⟩ : P.cocycles ρ₂ π₂ 0) = 0 := hmem
    have hc0 : c = 0 := by
      apply Subtype.ext
      apply AlternatingMap.ext
      intro x
      rw [← hr x]
      have := congrArg (fun z : P.cocycles ρ₂ π₂ 0 => z.1 x) h0
      simp only [LinearMap.compAlternatingMap_apply] at this
      rw [this]
      simp
    rw [hc0]
    exact Submodule.zero_mem _
  | succ q =>
    obtain ⟨b, hb, hdb⟩ := hmem
    refine ⟨r.1.compAlternatingMap b, compAlternatingMap_mem_cochains P r q hb, ?_⟩
    funext x
    rw [chevalleyEilenbergDifferential_compAlternatingMap r q b x]
    have hx := congrFun hdb x
    rw [hx]
    exact hr x

end Langlands.Archimedean.HarishChandraPair

namespace Langlands.Archimedean.GKModuleOrthogonal

open Langlands.Archimedean.ComplexTemperedComplement

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

private theorem commute_aeval' {S T : Module.End ℂ V} (h : Commute S T) (p : Polynomial ℂ) :
    Commute S (Polynomial.aeval T p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [map_add] using hp.add_right hq
  | monomial n c =>
    rw [Polynomial.aeval_monomial]
    exact (Algebra.commute_algebraMap_right c S).mul_right (h.pow_right n)

variable (B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ)
  (hB : ∀ v : V, B v v = 0 → v = 0)
  (T : Module.End ℂ V) (hT : ∀ x y, B (T x) y = B x (T y))
  (hAnn : ∀ v, ∃ p : Polynomial ℂ, p.Monic ∧ Polynomial.aeval T p v = 0)

include hB hT hAnn in
/-- A subspace invariant under a locally finite self-adjoint operator has an algebraic
orthogonal complement if its intersections with the monic polynomial kernels are
finite-dimensional. -/
theorem isCompl_orth_of_finite_inf_polynomialKernels (U : Submodule ℂ V)
    (hU : ∀ v ∈ U, T v ∈ U)
    (hFinite : ∀ p : Polynomial ℂ, p.Monic →
      FiniteDimensional ℂ ↥(U ⊓ LinearMap.ker (Polynomial.aeval T p))) :
    IsCompl U (orth B U) := by
  refine IsCompl.of_eq (inf_orth_eq_bot B hB U) (eq_top_iff.mpr ?_)
  intro v _
  obtain ⟨p, hp, hpv⟩ := hAnn v
  let S := U ⊓ LinearMap.ker (Polynomial.aeval T p)
  let : FiniteDimensional ℂ S := hFinite p hp
  let u := orthProj B hB S v
  have hu : u ∈ S := orthProj_mem B hB S v
  have hvu : v - u ∈ orth B S := sub_orthProj_mem B hB S v
  have hpu : Polynomial.aeval T p (v - u) = 0 := by
    rw [map_sub, hpv, LinearMap.mem_ker.mp hu.2, sub_zero]
  have huv : v - u ∈ orth B U := by
    intro w hw
    obtain ⟨q, hq, hqw⟩ := hAnn w
    let S' := U ⊓ LinearMap.ker (Polynomial.aeval T q)
    let : FiniteDimensional ℂ S' := hFinite q hq
    have hS' (x : V) (hx : x ∈ S') : T x ∈ S' := by
      refine ⟨hU x hx.1, LinearMap.mem_ker.mpr ?_⟩
      rw [← Module.End.mul_apply, (commute_aeval' (Commute.refl T) q).eq.symm,
        Module.End.mul_apply, LinearMap.mem_ker.mp hx.2, map_zero]
    let P := orthProj B hB S'
    have hPT : Commute P T := by
      apply LinearMap.ext
      intro x
      change P (T x) = T (P x)
      refine orthProj_unique B hB S'
        (orthProj_mem B hB S' _) (hS' _ (orthProj_mem B hB S' _))
        (sub_orthProj_mem B hB S' _) ?_
      intro y hy
      rw [← map_sub, hT]
      exact sub_orthProj_mem B hB S' x _ (hS' y hy)
    have hP : P (v - u) ∈ S' := orthProj_mem B hB S' _
    have hPS : P (v - u) ∈ S := by
      refine ⟨hP.1, LinearMap.mem_ker.mpr ?_⟩
      rw [← Module.End.mul_apply, (commute_aeval' hPT p).eq.symm,
        Module.End.mul_apply, hpu, map_zero]
    have hzero := sub_orthProj_mem B hB S' (v - u) (P (v - u)) hP
    rw [map_sub, LinearMap.sub_apply, hvu _ hPS, zero_sub, neg_eq_zero] at hzero
    have h := sub_orthProj_mem B hB S' (v - u) w ⟨hw, LinearMap.mem_ker.mpr hqw⟩
    rwa [hB _ hzero, sub_zero] at h
  have hv : v = u + (v - u) := by abel
  rw [hv]
  exact Submodule.add_mem_sup hu.1 huv

end Langlands.Archimedean.GKModuleOrthogonal
