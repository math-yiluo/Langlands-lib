import Langlands.Representation.CuspidalInduction.ApartmentCoordinates
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A depth-attainment criterion expressed directly in apartment coordinates.
Only positive values of the weak filtration are needed to create a plateau. -/
noncomputable section
namespace CuspidalInduction
variable {κ : Type*} [Field κ]
open Module Filter Topology Langlands
open scoped TensorProduct NNReal
universe u v w z p q k l

theorem apartment_depth
    {G : Type u} [Group G] [TopologicalSpace G]
    {X : Type v} [MulAction G X]
    {V : Type w} [AddCommGroup V] [Module κ V] [Nontrivial V]
    {I : Type z} [Finite I] {L : Type p} [AddCommGroup L]
    {D : Type q} [AddCommGroup D] [Module ℝ D]
    {A : Type k} [AddTorsor D A] {R : Type l} [Finite R]
    {π : Representation κ G V} (smooth : IsSmooth π)
    (K : X → ℝ≥0 → Subgroup G) (c : A → X)
    (b : Basis I ℤ L) (q : (ℝ ⊗[ℤ] L) →ₗ[ℝ] D) (o : A)
    (hq : Function.Surjective q)
    (covers : ∀ x : X, ∃ (g : G) (a : A), g • c a = x)
    (translations : ∀ m : L, ∃ g : G, ∀ a : A, g • c a = c (q ((-1:ℝ) ⊗ₜ[ℤ] m) +ᵥ a))
    (equiv : ∀ (g : G) (x : X) (s : ℝ≥0),
      K (g • x) s = (K x s).map (MulAut.conj g).toMonoidHom)
    (basis : ∀ x, (𝓝 (1 : G)).HasBasis (fun _ : ℝ≥0 => True)
      (fun s => (K x s : Set G)))
    (J : A → ℝ≥0 → Subgroup G) (Z : ℝ≥0 → Subgroup G)
    (U : A → R → ℝ → Subgroup G) (a : R → D →ₗ[ℝ] ℝ)
    (weak : ∀ x s, J x s = Z s ⊔ ⨆ i, U x i s)
    (central : Antitone Z) (root : ∀ x i, Antitone (U x i))
    (shift : ∀ x d i r, U (d +ᵥ x) i r = U x i (r - a i d))
    (plateau : ∀ x r, ∃ t > r, ∀ s, r < s → s ≤ t → J x s = K (c x) r)
    (strict : ∀ x r s, r < s → J x s ≤ K (c x) r) :
    IsLeast (depths π K) (depth π K) := by
  let A₀ := coordPoint b q o
  let α : R → (I → ℝ) →L[ℝ] ℝ := fun i =>
    LinearMap.toContinuousLinearMap
      ((a i).comp (q.comp (b.baseChange ℝ).equivFun.symm.toLinearMap))
  refine cube_depth smooth K (c ∘ A₀) ?_ (cube_period b q o c translations) equiv
    (basis _) (J ∘ A₀) Z (U ∘ A₀) α (fun v => weak (A₀ v)) central
    (fun v => root (A₀ v)) ?_ ?_ (fun v => strict (A₀ v))
  · intro x
    obtain ⟨g,y,rfl⟩ := covers x
    obtain ⟨v,rfl⟩ := coordPoint_surjective b q o hq y
    exact ⟨g⁻¹,v,inv_smul_smul _ _⟩
  · intro v w i r
    have e := shift (A₀ v) (A₀ w -ᵥ A₀ v) i r
    rw [vsub_vadd] at e
    unfold A₀ at e
    rw [coordPoint_vsub] at e
    exact e
  · intro v r
    obtain ⟨t,ht,h⟩ := plateau (A₀ v) r
    exact ⟨t,ht,h t ht le_rfl⟩
end CuspidalInduction
