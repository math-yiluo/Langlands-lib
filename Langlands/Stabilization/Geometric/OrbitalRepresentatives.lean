import Langlands.Stabilization.Geometric.ProductTransform
import Langlands.Endoscopy.SimultaneousTransferQuotient

/-! # Function representatives and distribution values of global epsilon classes -/

noncomputable section
set_option autoImplicit false
open scoped Classical
open Langlands.Stabilization.Ordinary.TestRestrictions
open Langlands.Endoscopy.SimultaneousTransfer

universe u v w t r z k l d

namespace Langlands.Stabilization.Geometric

section Local

variable (A : Tests.{u,v}) {M : Type w} (r : A.Test →ₗ[ℂ] (M → ℂ))
  (hr : Function.Injective r)

/-- Realization of a local class by its regular values. -/
def regularValues : A.Q →ₗ[ℂ] (A.Index → ℂ) := LinearMap.pi A.eval

theorem regularValues_injective : Function.Injective (regularValues A) := by
  intro x y h
  exact (orbitalQuotient A).2 x y (congrFun h)

/-- Evaluate orbital integrals on the image of `r`, extending linearly off that image. -/
def orbitalOnFunctions : (M → ℂ) →ₗ[ℂ] (A.Index → ℂ) :=
  ((regularValues A).comp A.classOf).comp
    (r.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hr)).choose

@[simp] theorem orbitalOnFunctions_apply (f : A.Test) :
    orbitalOnFunctions A r hr (r f) = regularValues A (A.classOf f) := by
  let e := r.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hr)
  change regularValues A (A.classOf (e.choose (r f))) = _
  rw [← LinearMap.comp_apply e.choose, e.choose_spec, LinearMap.id_apply]

/-- Evaluate distributions on the image of the regular values. -/
def fromRegular {Γ : Type t} (L : A.Q →ₗ[ℂ] (Γ → ℂ)) : (A.Index → ℂ) →ₗ[ℂ] (Γ → ℂ) :=
  L.comp ((regularValues A).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (regularValues_injective A))).choose

@[simp] theorem fromRegular_apply {Γ : Type t} (L : A.Q →ₗ[ℂ] (Γ → ℂ)) (x : A.Q) :
    fromRegular A L (regularValues A x) = L x := by
  let e := (regularValues A).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (regularValues_injective A))
  change L (e.choose (regularValues A x)) = _
  rw [← LinearMap.comp_apply e.choose, e.choose_spec, LinearMap.id_apply]

theorem fromRegular_comp {Γ : Type t} (L : A.Q →ₗ[ℂ] (Γ → ℂ))
    {H : Type r} [AddCommGroup H] [Module ℂ H] (a : H →ₗ[ℂ] A.Q) :
    (fromRegular A L).comp ((regularValues A).comp a) = L.comp a :=
  LinearMap.ext fun _ => fromRegular_apply _ _ _

end Local

variable {V : Type z} [Fintype V] (O : V → Tests.{u,v}) {M : V → Type w}
  (r : ∀ i, (O i).Test →ₗ[ℂ] (M i → ℂ)) (hr : ∀ i, Function.Injective (r i))
  {Γ : V → Type t} (L : ∀ i, (O i).Q →ₗ[ℂ] (Γ i → ℂ))

/-- On products of representatives this is the product of local regular orbital integrals. -/
def regularOrbitalProduct : ((∀ i, M i) → ℂ) →ₗ[ℂ] ((∀ i, (O i).Index) → ℂ) :=
  productTransform fun i => orbitalOnFunctions (O i) (r i) (hr i)

/-- Distribution values obtained from the regular orbital function alone. -/
def distributionProduct : ((∀ i, (O i).Index) → ℂ) →ₗ[ℂ] ((∀ i, Γ i) → ℂ) :=
  productTransform fun i => fromRegular (O i) (L i)

theorem regularOrbitalProduct_apply (f : ∀ i, (O i).Test) :
    regularOrbitalProduct O r hr (fun x => ∏ i, r i (f i) (x i)) =
      fun γ => ∏ i, (O i).orbital (γ i) (f i) := by
  rw [regularOrbitalProduct, productTransform_prod _ (fun i => r i (f i))]
  simp only [orbitalOnFunctions_apply]
  rfl

theorem distributionProduct_apply (x : ∀ i, (O i).Q) :
    distributionProduct O L (fun γ => ∏ i, (O i).eval (γ i) (x i)) =
      fun δ => ∏ i, L i (x i) (δ i) := by
  exact (productTransform_prod (fun i => fromRegular (O i) (L i))
    (fun i => regularValues (O i) (x i))).trans (by simp only [fromRegular_apply])

variable {H : V → Type r} [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
  {T : Type k} [AddCommGroup T] [Module ℂ T] {U : V → Type l} [∀ i, Nonempty (U i)]
  {p : MultilinearMap ℂ H T} (D : ProductEvaluation p U)
  (s : Finset V) (J : ∀ i, Submodule ℂ (H i))
  (a : ∀ v : s, J v →ₗ[ℂ] (O v).Q) (b : ∀ i, H i →ₗ[ℂ] (O i).Q)
  (E : ∀ v : s, Submodule ℂ (M v → ℂ)) (B : ∀ i, Submodule ℂ (M i → ℂ))
  (hb : ∀ i x, ∃ f : (O i).Test, r i f ∈ B i ∧ (O i).classOf f = b i x)

include hb in
theorem ProductEvaluation.epsilon_representative
    (ha : ∀ (v : s) x, ∃ f : (O v).Test, r v f ∈ E v ∧ (O v).classOf f = a v x)
    (x : globalZero p Set.univ J) :
    ∃ g ∈ singlePlaceSpan s (fun v => E v ⊓ LinearMap.range (r v))
        (fun i => B i ⊓ LinearMap.range (r i)), regularOrbitalProduct O r hr g =
      D.epsilon s J (fun v => (regularValues (O v)).comp (a v))
        (fun i => (regularValues (O i)).comp (b i)) x := by
  apply Submodule.mem_map.mp
  rw [regularOrbitalProduct, map_singlePlaceSpan]
  apply D.epsilon_mem
  · intro v y
    obtain ⟨f, hf, he⟩ := ha v y
    exact ⟨_, ⟨hf, ⟨f, rfl⟩⟩, by rw [orbitalOnFunctions_apply, he]; rfl⟩
  · intro i y
    obtain ⟨f, hf, he⟩ := hb i y
    exact ⟨_, ⟨hf, ⟨f, rfl⟩⟩, by rw [orbitalOnFunctions_apply, he]; rfl⟩

theorem ProductEvaluation.epsilon_distributions (x : globalZero p Set.univ J) :
    distributionProduct O L (D.epsilon s J (fun v => (regularValues (O v)).comp (a v))
        (fun i => (regularValues (O i)).comp (b i)) x) =
      D.epsilon s J (fun v => (L v).comp (a v)) (fun i => (L i).comp (b i)) x := by
  rw [distributionProduct, D.transform_epsilon]
  simp only [fromRegular_comp]

variable {S : V → Type d} [∀ i, AddCommGroup (S i)] [∀ i, Module ℂ (S i)]
  (σ : ∀ i, H i →ₗ[ℂ] S i) (q : T →ₗ[ℂ] PiTensorProduct ℂ S)
  (hq : ∀ f, q (p f) = PiTensorProduct.tprod ℂ (fun i => σ i (f i)))
  (c : ∀ v : s, (J v ⊓ LinearMap.ker (σ v) : Submodule ℂ (H v)) →ₗ[ℂ] (O v).Q)
  (hk : ∀ i, LinearMap.ker (σ i) ≤ LinearMap.ker (b i))

omit [Fintype V] in
include hk in
private theorem regularValues_kernel (i : V) :
    LinearMap.ker (σ i) ≤ LinearMap.ker ((regularValues (O i)).comp (b i)) := by
  intro x hx
  rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mem_ker.mp (hk i hx), map_zero]

include hq hb hk in
theorem ProductEvaluation.unstableEpsilon_representative
    (hc : ∀ (v : s) x, ∃ f : (O v).Test, r v f ∈ E v ∧ (O v).classOf f = c v x)
    (x : (globalZero p Set.univ J ⊓ LinearMap.ker q : Submodule ℂ T)) :
    ∃ g ∈ singlePlaceSpan s (fun v => E v ⊓ LinearMap.range (r v))
        (fun i => B i ⊓ LinearMap.range (r i)), regularOrbitalProduct O r hr g =
      D.unstableEpsilon s J (fun i => (regularValues (O i)).comp (b i)) σ q
        (fun v => (regularValues (O v)).comp (c v)) x := by
  apply Submodule.mem_map.mp
  rw [regularOrbitalProduct, map_singlePlaceSpan]
  apply D.unstableEpsilon_mem _ _ _ _ _ hq _ _ _ (regularValues_kernel O b σ hk)
  · intro v y
    obtain ⟨f, hf, he⟩ := hc v y
    exact ⟨_, ⟨hf, ⟨f, rfl⟩⟩, by rw [orbitalOnFunctions_apply, he]; rfl⟩
  · intro i y
    obtain ⟨f, hf, he⟩ := hb i y
    exact ⟨_, ⟨hf, ⟨f, rfl⟩⟩, by rw [orbitalOnFunctions_apply, he]; rfl⟩

include hq hk in
theorem ProductEvaluation.unstableEpsilon_distributions
    (x : (globalZero p Set.univ J ⊓ LinearMap.ker q : Submodule ℂ T)) :
    distributionProduct O L (D.unstableEpsilon s J (fun i => (regularValues (O i)).comp (b i))
        σ q (fun v => (regularValues (O v)).comp (c v)) x) =
      D.unstableEpsilon s J (fun i => (L i).comp (b i)) σ q (fun v => (L v).comp (c v)) x := by
  rw [distributionProduct, D.transform_unstableEpsilon _ _ _ _ _ _ hq _ (regularValues_kernel O b σ hk)]
  simp only [fromRegular_comp]

end Langlands.Stabilization.Geometric
