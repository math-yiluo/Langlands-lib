import Langlands.Stabilization.Local.Weighted.Expansions.RationalSpace
import Langlands.LinearAlgebra.GMFamilies

/-! # Naturality of the unipotent logarithmic coefficient at a covering -/

noncomputable section
open Classical Filter Langlands.Endoscopy.Weighted.LogGerm Langlands.GMFamily
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped TensorProduct
namespace Langlands.Stabilization.Local.Weighted
open Expansions
universe u v w x y a z

/-- The square of MW III.3.2(2) in Haar coordinates, on the two local
fibres. The assumptions on `P` specify induction kernels and its action
on the normalized orbital generators. -/
def CoverTensorLaws : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (I K : Type) [Fintype I] [Fintype K]
    (ξ : Torus F I →* Torus F K) (ψ : Torus F K →* Torus F I) (d : ℕ),
    0 < d → Continuous ξ → Continuous ψ → (∀ t, ψ (ξ t) = t ^ d) → (∀ t, ξ (ψ t) = t ^ d) →
    ∀ (b : (K → ℤ) →ₗ[ℤ] (I → ℤ)) (B : (K → ℝ) →ₗ[ℝ] (I → ℝ)),
    Function.Injective B → (∀ m : K → ℤ, B (fun i => (m i : ℝ)) = fun j => (b m j : ℝ)) →
    ∀ (S : Finset (K → ℤ)), (∀ m ∈ S, ∀ t, eval m (ξ t) = eval (b m) t) →
    ∀ (n : ℕ) (J : Submodule ℤ (K → ℤ)),
    let T := S.image b
    ∀ (A D : Tests.{v,w}) (p : Filter A.Index) (r : Filter D.Index)
      {X Y : Type x} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
      (s : X →ₗ[ℂ] A.Q) (t : Y →ₗ[ℂ] D.Q) (ι κ : Type y)
      (L : Module.Basis ι ℂ (geometricAt A p)) (M : Module.Basis κ ℂ (geometricAt D r))
      (P : geometricAt A p →ₗ[ℂ] geometricAt D r)
      (hP : orbitalAnn p s ≤ (orbitalAnn r t).comap P),
    let Q := (orbitalAnn p s).mapQ (orbitalAnn r t) P hP
    ∀ {E : Type a} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {H : Type z} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (q : E →ₗ[ℝ] H) (v : Module.Basis (Fin n) ℝ E),
    gramVolume (q ∘ v) = gramVolume v →
    ∀ (χ : (I → ℤ) → Module.Dual ℝ E) (η : (K → ℤ) → Module.Dual ℝ H),
    (∀ m ∈ S, ∀ x, χ (b m) x = η m (q x)) →
    ∀ (ρ : ι → (I → ℤ) → E) (τ : κ → (K → ℤ) → H),
    (∀ i, P (L i) = 0 ∨ ∃ j c, P (L i) = (c : ℂ) • M j ∧ ∀ m ∈ S, q (ρ i (b m)) = τ j m) →
    let f := fun i => basisWeight χ (ρ i)
    let g := fun j => basisWeight η (τ j)
    (∃ (e : U F S n J ≃ₗ[ℂ] U F T n (J.map b))
       (hf : ∀ i, germ F I (classSum F T n (J.map b) (f i)) ∈ U F T n (J.map b))
       (hg : ∀ j, germ F K (classSum F S n J (g j)) ∈ U F S n J),
       (∀ u a, u.val = germ F K a → (e u).val = germ F I (a ∘ ξ)) ∧
       (TensorProduct.map e.symm.toLinearMap Q).comp (rhoJ p s L F T n (J.map b) f hf) =
         (rhoJ r t M F S n J g hg).comp P) ∧
    ∀ N : ℕ, 0 < N →
    ∃ (e : rationalU F N S n J ≃ₗ[ℂ] rationalU F N T n (J.map b))
      (hf : ∀ i, germ F I (rationalClassSum F N T n (J.map b) (f i)) ∈ rationalU F N T n (J.map b))
      (hg : ∀ j, germ F K (rationalClassSum F N S n J (g j)) ∈ rationalU F N S n J),
      (∀ u a, u.val = germ F K a → (e u).val = germ F I (a ∘ ξ)) ∧
      (TensorProduct.map e.symm.toLinearMap Q).comp (rationalRhoJ F N p s L T n (J.map b) f hf) =
        (rationalRhoJ F N r t M S n J g hg).comp P

#check Langlands.Stabilization.Local.Weighted.CoverTensorLaws
end Langlands.Stabilization.Local.Weighted
