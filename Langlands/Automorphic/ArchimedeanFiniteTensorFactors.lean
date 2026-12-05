import Langlands.Algebra.PerfectTensorPairing
import Langlands.Automorphic.CuspidalArchimedeanPlaceComponent
import Langlands.Representation.Archimedean.GKModuleDensity
import Langlands.Representation.Smooth.Definitions
import Mathlib.RepresentationTheory.Irreducible

/-! # Finite factors of a tensor realization -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Automorphic.PlaceComponent

open Langlands.Archimedean
open Langlands.Algebra (tensorContraction tensorContraction_map tensorContraction_tmul)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K 𝔤 G X Y Z : Type*} [Group K] [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [Group G]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]

/-- Insertion of a fixed vector in the first factor of an injective tensor realization. -/
def tensorSlice (Ξ : X ⊗[ℂ] Y →ₗ[ℂ] Z) (x : X) : Y →ₗ[ℂ] Z :=
  Ξ ∘ₗ TensorProduct.mk ℂ X Y x

@[simp] theorem tensorSlice_apply (Ξ : X ⊗[ℂ] Y →ₗ[ℂ] Z) (x : X) (y : Y) :
    tensorSlice Ξ x y = Ξ (x ⊗ₜ[ℂ] y) := rfl

theorem tensorSlice_injective {Ξ : X ⊗[ℂ] Y →ₗ[ℂ] Z} (hΞ : Function.Injective Ξ)
    {x : X} (hx : x ≠ 0) : Function.Injective (tensorSlice Ξ x) := by
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one ℂ hx
  intro y y' h
  have h' := congrArg (fun t => tensorContraction t ℓ) (hΞ h)
  change tensorContraction (x ⊗ₜ[ℂ] y) ℓ = tensorContraction (x ⊗ₜ[ℂ] y') ℓ at h'
  simpa only [tensorContraction_tmul, hℓ, one_smul] using h'

section JointIrreducibility

variable (ρ : Representation ℂ K X) (π : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ X)
  (τ : Representation ℂ G Y)
  (κ : Representation ℂ K Z) (dκ : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ Z) (σ : Representation ℂ G Z)
  (M : Submodule ℂ Z) (Ξ : X ⊗[ℂ] Y →ₗ[ℂ] Z)

/-- A nonzero injective tensor realization inside a jointly irreducible space is onto that
space, and its finite factor is irreducible. -/
theorem range_eq_and_irreducible_of_tensor [Nontrivial X] [Nontrivial Y]
    (hΞ : Function.Injective Ξ) (hM : LinearMap.range Ξ ≤ M)
    (hK : ∀ k, Ξ ∘ₗ (ρ k).rTensor Y = κ k ∘ₗ Ξ)
    (hLie : ∀ a, Ξ ∘ₗ (π a).rTensor Y = dκ a ∘ₗ Ξ)
    (hG : ∀ g, Ξ ∘ₗ (τ g).lTensor X = σ g ∘ₗ Ξ)
    (hIrr : ∀ S : Submodule ℂ Z, S ≤ M → IsStable κ dκ S →
      (∀ g, ∀ z ∈ S, σ g z ∈ S) → S = ⊥ ∨ S = M) :
    LinearMap.range Ξ = M ∧ τ.IsIrreducible := by
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  obtain ⟨y, hy⟩ := exists_ne (0 : Y)
  have hinj := tensorSlice_injective (Y := Y) hΞ hx
  have hRange : LinearMap.range Ξ = M := by
    rcases hIrr (LinearMap.range Ξ) hM
        ⟨by
          rintro k _ ⟨t, rfl⟩
          exact ⟨(ρ k).rTensor Y t, LinearMap.congr_fun (hK k) t⟩, by
          rintro a _ ⟨t, rfl⟩
          exact ⟨(π a).rTensor Y t, LinearMap.congr_fun (hLie a) t⟩⟩
        (by
          rintro g _ ⟨t, rfl⟩
          exact ⟨(τ g).lTensor X t, LinearMap.congr_fun (hG g) t⟩)
      with hb | ht
    · have hmem : Ξ (x ⊗ₜ[ℂ] y) ∈ LinearMap.range Ξ := ⟨_, rfl⟩
      rw [hb, Submodule.mem_bot] at hmem
      exact (hy (hinj (hmem.trans (map_zero _).symm))).elim
    · exact ht
  have hne : (⊥ : Subrepresentation τ) ≠ ⊤ := by
    intro h
    have hmem : y ∈ (⊤ : Subrepresentation τ).toSubmodule := Submodule.mem_top
    rw [← h] at hmem
    change y ∈ (⊥ : Submodule ℂ Y) at hmem
    rw [Submodule.mem_bot] at hmem
    exact hy hmem
  let : Nontrivial (Subrepresentation τ) := ⟨⟨⊥, ⊤, hne⟩⟩
  refine ⟨hRange, ⟨?_⟩⟩
  intro S
  let j := S.toSubmodule.subtype.lTensor X
  let ΞS := Ξ ∘ₗ j
  have hSK (k : K) :
      ΞS ∘ₗ (ρ k).rTensor S.toSubmodule = κ k ∘ₗ ΞS := by
    apply TensorProduct.ext'
    intro a b
    simpa [ΞS, j] using LinearMap.congr_fun (hK k) (a ⊗ₜ[ℂ] (b : Y))
  have hSL (a : 𝔤) :
      ΞS ∘ₗ (π a).rTensor S.toSubmodule = dκ a ∘ₗ ΞS := by
    apply TensorProduct.ext'
    intro b c
    simpa [ΞS, j] using LinearMap.congr_fun (hLie a) (b ⊗ₜ[ℂ] (c : Y))
  have hSG (g : G) :
      ΞS ∘ₗ (S.toRepresentation g).lTensor X = σ g ∘ₗ ΞS := by
    apply TensorProduct.ext'
    intro a b
    have hb : ((S.toRepresentation g) b : Y) = τ g (b : Y) := rfl
    simpa [ΞS, j, hb] using LinearMap.congr_fun (hG g) (a ⊗ₜ[ℂ] (b : Y))
  have hSM : LinearMap.range ΞS ≤ M := fun _ ⟨t, ht⟩ => hM ⟨j t, ht⟩
  rcases hIrr (LinearMap.range ΞS) hSM
      ⟨by
        rintro k _ ⟨t, rfl⟩
        exact ⟨(ρ k).rTensor S.toSubmodule t, LinearMap.congr_fun (hSK k) t⟩, by
        rintro a _ ⟨t, rfl⟩
        exact ⟨(π a).rTensor S.toSubmodule t, LinearMap.congr_fun (hSL a) t⟩⟩
      (by
        rintro g _ ⟨t, rfl⟩
        exact ⟨(S.toRepresentation g).lTensor X t, LinearMap.congr_fun (hSG g) t⟩)
    with hb | ht
  · left
    apply Subrepresentation.toSubmodule_injective
    apply eq_bot_iff.mpr
    intro z hz
    have hmem : ΞS (x ⊗ₜ[ℂ] (⟨z, hz⟩ : S.toSubmodule)) ∈ LinearMap.range ΞS := ⟨_, rfl⟩
    rw [hb, Submodule.mem_bot] at hmem
    change z = 0
    exact hinj ((show tensorSlice Ξ x z = 0 by simpa [ΞS, j] using hmem).trans
      (map_zero _).symm)
  · right
    obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one ℂ hx
    apply Subrepresentation.toSubmodule_injective
    apply eq_top_iff.mpr
    intro z _
    have hm : Ξ (x ⊗ₜ[ℂ] z) ∈ LinearMap.range ΞS := by
      rw [ht]
      exact hM ⟨_, rfl⟩
    obtain ⟨t, ht⟩ := hm
    have he := congrArg (fun u => tensorContraction u ℓ) (hΞ ht)
    change tensorContraction (TensorProduct.map LinearMap.id S.toSubmodule.subtype t) ℓ =
      tensorContraction (x ⊗ₜ[ℂ] z) ℓ at he
    rw [tensorContraction_map, tensorContraction_tmul, hℓ, one_smul] at he
    exact he ▸ (tensorContraction t (LinearMap.id.dualMap ℓ)).2

end JointIrreducibility

section Admissibility

variable [TopologicalSpace K] [TopologicalSpace G]
  (ρ : Representation ℂ K X) (τ : Representation ℂ G Y)
  (κ : Representation ℂ K Z) (σ : Representation ℂ G Z)
  (M : Submodule ℂ Z) (Ξ : X ⊗[ℂ] Y →ₗ[ℂ] Z)

/-- Smoothness and finite compact-type multiplicities at open levels give admissibility of
the finite factor. -/
theorem admissible_of_tensor [Nontrivial X]
    (hΞ : Function.Injective Ξ) (hM : LinearMap.range Ξ ≤ M)
    (hK : ∀ k, Ξ ∘ₗ (ρ k).rTensor Y = κ k ∘ₗ Ξ)
    (hG : ∀ g, Ξ ∘ₗ (τ g).lTensor X = σ g ∘ₗ Ξ)
    (hSmooth : ∀ z ∈ M, IsSmoothVector σ z)
    (hAdm : ∀ H : OpenSubgroup G, IsAdmissible κ (M ⊓ fixedVectors σ H.toSubgroup))
    (hFinite : ∀ x, FiniteVectors.IsFiniteVector ρ x)
    (hCont : ∀ (x : X) (l : X →ₗ[ℂ] ℂ), Continuous fun k => l (ρ k x)) :
    Langlands.IsAdmissible τ := by
  classical
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have hinj := tensorSlice_injective (Y := Y) hΞ hx
  refine ⟨?_, ?_⟩
  · intro y
    obtain ⟨H, hH⟩ := hSmooth (Ξ (x ⊗ₜ[ℂ] y)) (hM ⟨_, rfl⟩)
    refine ⟨H, ?_⟩
    change ∀ g : H, τ (g : G) y = y
    intro g
    apply hinj
    simpa only [tensorSlice_apply, LinearMap.comp_apply, LinearMap.lTensor_tmul] using
      (LinearMap.congr_fun (hG g) (x ⊗ₜ[ℂ] y)).trans (hH g)
  · intro H
    let F := FiniteVectors.orbitSpan ρ x
    have : FiniteDimensional ℂ F := hFinite x
    let b := Module.finBasis ℂ F
    have hF (k : K) : ∀ w ∈ F, ρ k w ∈ F := fun _ hw =>
      (FiniteVectors.orbitSubrepresentation ρ x).apply_mem_toSubmodule k hw
    let χ := GKModuleDensity.matrixRep F hF b
    let i := GKModuleDensity.inclusion F b
    let θ : Y →ₗ[ℂ] ((Fin (Module.finrank ℂ F) → ℂ) →ₗ[ℂ] Z) :=
      (LinearMap.llcomp ℂ _ _ _).flip i ∘ₗ (TensorProduct.curry Ξ).flip
    have hθ (y : Y) (a : Fin (Module.finrank ℂ F) → ℂ) :
        θ y a = Ξ (i a ⊗ₜ[ℂ] y) := rfl
    let I := intertwiners κ (M ⊓ fixedVectors σ H.toSubgroup) (Module.finrank ℂ F) χ
    have hI (y : fixedVectors τ H.toSubgroup) : θ y ∈ I := by
      refine ⟨fun a => ⟨hM ⟨_, (hθ _ _).symm⟩, ?_⟩, ?_⟩
      · change ∀ g : H, σ (g : G) (θ y a) = θ y a
        intro g
        rw [hθ, ← show Ξ ((τ (g : G)).lTensor X (i a ⊗ₜ[ℂ] (y : Y))) =
            σ (g : G) (Ξ (i a ⊗ₜ[ℂ] (y : Y))) from LinearMap.congr_fun (hG g) _,
          LinearMap.lTensor_tmul, show τ (g : G) (y : Y) = y from y.2 g]
      · intro k a
        rw [hθ, hθ, GKModuleDensity.inclusion_mem F hF b k a]
        exact LinearMap.congr_fun (hK k) (i a ⊗ₜ[ℂ] (y : Y))
    let Θ : fixedVectors τ H.toSubgroup →ₗ[ℂ] I :=
      (θ.comp (fixedVectors τ H.toSubgroup).subtype).codRestrict I hI
    have hΘ : Function.Injective Θ := by
      intro y y' h
      apply Subtype.ext
      let a := b.equivFun ⟨x, FiniteVectors.self_mem_orbitSpan ρ x⟩
      have ha : i a = x := congrArg Subtype.val (b.equivFun.symm_apply_apply _)
      have hh := LinearMap.congr_fun (congrArg Subtype.val h) a
      change θ (y : Y) a = θ (y' : Y) a at hh
      rw [hθ, hθ, ha] at hh
      exact hinj hh
    have := hAdm H _ χ (GKModuleDensity.continuous_matrixRep F hF b hCont)
    exact Module.Finite.of_injective Θ hΘ

end Admissibility
end Langlands.Automorphic.PlaceComponent
