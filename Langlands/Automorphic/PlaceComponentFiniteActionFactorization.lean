import Langlands.Shimura.Unitary.SimilitudeAutomorphicFactorization
import Langlands.Automorphic.ArchimedeanFiniteTensorFactors
import Langlands.Automorphic.PlaceComponentDetection

/-! # Tensor factorization of a jointly irreducible space with a smooth finite action

See `PlaceComponentFiniteActionFactorization.md`.
-/

noncomputable section

universe u

open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Automorphic.PlaceComponent

open Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
  {V : Type u} [AddCommGroup V] [Module ℂ V]
  {G : Type*} [Group G] [TopologicalSpace G]
  (κ : Representation ℂ K V) (π : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ V) (σ : Representation ℂ G V)
  (M : Submodule ℂ V)

/-- The vectors of `M` fixed by a subgroup `H` of `G`. -/
def levelPart (H : Subgroup G) : Submodule ℂ V := M ⊓ fixedVectors σ H

omit [TopologicalSpace G] in
theorem mem_levelPart (H : Subgroup G) (x : V) :
    x ∈ levelPart σ M H ↔ x ∈ M ∧ x ∈ fixedVectors σ H := Iff.rfl

/-- **An irreducible admissible `(𝔤, K)`-submodule of a jointly irreducible space.** Let `κ`
be locally finite and weakly continuous, and let `M ≠ 0` be stable under `κ`, `π` and a
commuting action `σ` of `G`, with no stable subspaces other than `0` and `M`. If every vector
of `M` is fixed by an open subgroup of `G`, and the vectors of `M` fixed by any open subgroup
(`levelPart`) are `K`-admissible, then `M` contains a subspace that is irreducible and
admissible for `κ` and `π`. -/
theorem exists_isIrreducible_isAdmissible_of_finiteAction
    (hfin : IsLocallyFinite κ) (hweak : IsWeaklyContinuous κ) (hM0 : M ≠ ⊥)
    (hMs : IsStable κ π M) (hMf : ∀ (g : G), ∀ x ∈ M, σ g x ∈ M)
    (hσκ : ∀ (g : G) (k : K) (x : V), σ g (κ k x) = κ k (σ g x))
    (hσπ : ∀ (g : G) (X : 𝔤) (x : V), σ g (π X x) = π X (σ g x))
    (hirr : ∀ N : Submodule ℂ V, N ≤ M → IsStable κ π N →
      (∀ (g : G), ∀ x ∈ N, σ g x ∈ N) → N = ⊥ ∨ N = M)
    (hsm : ∀ x ∈ M, IsSmoothVector σ x)
    (hadm : ∀ H : OpenSubgroup G, IsAdmissible κ (levelPart σ M H.toSubgroup)) :
    ∃ W : Submodule ℂ V, W ≤ M ∧ IsIrreducible κ π W ∧ IsAdmissible κ W := by
  obtain ⟨x₀, hx₀M, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM0
  obtain ⟨H, hH⟩ := hsm x₀ hx₀M
  obtain ⟨d, τ, hτ, hx₀τ⟩ := exists_not_mem_freeSet (π := π) hfin hweak hx₀
  -- the free vectors of `M` form a subspace stable under everything; it misses `x₀`
  let F := freeSet π hfin hweak τ ⊓ M
  have hF : F = ⊥ := by
    rcases hirr F inf_le_right
        ⟨fun k x hx => ⟨freeSet_compact k hx.1, hMs.1 k x hx.2⟩,
          fun X x hx => ⟨freeSet_lie X hx.1, hMs.2 X x hx.2⟩⟩
        (fun g x hx => ⟨freeSet_map (σ g) (fun k y => hσκ g k y) (fun X y => hσπ g X y) hx.1,
          hMf g x hx.2⟩) with h | h
    · exact h
    · exact absurd (h.symm ▸ hx₀M : x₀ ∈ F).1 hx₀τ
  let MU := levelPart σ M H.toSubgroup
  have hdet : ∀ N : Submodule ℂ V, N ≤ MU → IsStable κ π N → N ≠ ⊥ →
      intertwiners κ N d τ ≠ ⊥ := by
    intro N hNU hNs hN0 hbot
    obtain ⟨x, hxN, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN0
    apply hx0
    have hxF : x ∈ F := ⟨free_mono κ (hull_le κ π hNs hxN) τ hbot, (hNU hxN).1⟩
    rw [hF] at hxF
    exact (Submodule.mem_bot ℂ).mp hxF
  have hUs : IsStable κ π MU := by
    refine ⟨fun k x hx => ⟨hMs.1 k x hx.1, fun u => ?_⟩,
      fun X x hx => ⟨hMs.2 X x hx.1, fun u => ?_⟩⟩
    · have h1 : σ u.1 x = x := hx.2 u
      change σ u.1 (κ k x) = κ k x
      rw [hσκ, h1]
    · have h1 : σ u.1 x = x := hx.2 u
      change σ u.1 (π X x) = π X x
      rw [hσπ, h1]
  have hU0 : MU ≠ ⊥ := by
    intro h
    apply hx₀
    have hmem : x₀ ∈ MU := ⟨hx₀M, hH⟩
    rw [h] at hmem
    exact (Submodule.mem_bot ℂ).mp hmem
  obtain ⟨W, hWU, hWi, hWa⟩ := exists_isIrreducible_isAdmissible κ π hUs (hadm H) hU0 τ hτ hdet
  exact ⟨W, hWU.trans inf_le_left, hWi, hWa⟩

/-- **Tensor factorization of a jointly irreducible space.** Under the hypotheses of
`exists_isIrreducible_isAdmissible_of_finiteAction`, `M` contains an irreducible admissible
`(𝔤, K)`-module `W`, and there are an irreducible admissible representation `τ` of `G` on a
nonzero space `Y` and an injective linear map `Ξ : W ⊗ Y → V` with range `M` that intertwines
`K` and `𝔤` on the first factor and `G` on the second factor with `κ`, `π` and `σ`. -/
theorem exists_tensorFactorization_of_finiteAction
    (hfin : IsLocallyFinite κ) (hweak : IsWeaklyContinuous κ) (hM0 : M ≠ ⊥)
    (hMs : IsStable κ π M) (hMf : ∀ (g : G), ∀ x ∈ M, σ g x ∈ M)
    (hσκ : ∀ (g : G) (k : K) (x : V), σ g (κ k x) = κ k (σ g x))
    (hσπ : ∀ (g : G) (X : 𝔤) (x : V), σ g (π X x) = π X (σ g x))
    (hirr : ∀ N : Submodule ℂ V, N ≤ M → IsStable κ π N →
      (∀ (g : G), ∀ x ∈ N, σ g x ∈ N) → N = ⊥ ∨ N = M)
    (hsm : ∀ x ∈ M, IsSmoothVector σ x)
    (hadm : ∀ H : OpenSubgroup G, IsAdmissible κ (levelPart σ M H.toSubgroup)) :
    ∃ (W : Submodule ℂ V) (hW : IsIrreducible κ π W), W ≤ M ∧ IsAdmissible κ W ∧
      ∃ (Y : Type u) (_ : AddCommGroup Y) (_ : Module ℂ Y) (τ : Representation ℂ G Y)
        (Ξ : W ⊗[ℂ] Y →ₗ[ℂ] V), Nontrivial Y ∧ Function.Injective Ξ ∧
        LinearMap.range Ξ = M ∧ τ.IsIrreducible ∧ Langlands.IsAdmissible τ ∧
        (∀ k : K, Ξ ∘ₗ (restrictCompact hW.2.1 k).rTensor Y = κ k ∘ₗ Ξ) ∧
        (∀ X : 𝔤, Ξ ∘ₗ (restrictLie hW.2.1 X).rTensor Y = π X ∘ₗ Ξ) ∧
        ∀ g : G, Ξ ∘ₗ (τ g).lTensor W = σ g ∘ₗ Ξ := by
  obtain ⟨W, hWM, hWi, hWa⟩ := exists_isIrreducible_isAdmissible_of_finiteAction κ π σ M
    hfin hweak hM0 hMs hMf hσκ hσπ hirr hsm hadm
  have hW := hWi.2.1
  have hfinW (v : W) : ∃ F : Submodule ℂ W, v ∈ F ∧ FiniteDimensional ℂ F ∧
      ∀ (k : K), ∀ w ∈ F, restrictCompact hW k w ∈ F := by
    obtain ⟨E, hE, hvE, hEs⟩ := hfin v.1
    refine ⟨E.comap W.subtype, hvE, ?_, fun k w hw => hEs k w hw⟩
    exact Module.Finite.of_injective
      (W.subtype.restrict (p := E.comap W.subtype) (q := E) fun x hx => hx)
      fun a b h => by
        have h' := congrArg (fun z : E => (z : V)) h
        exact Subtype.ext (Subtype.ext h')
  have hcontW (v : W) (ℓ : W →ₗ[ℂ] ℂ) : Continuous fun k : K => ℓ (restrictCompact hW k v) := by
    obtain ⟨g, hg⟩ := LinearMap.exists_extend ℓ
    have heq : (fun k : K => ℓ (restrictCompact hW k v)) = fun k => g (κ k v) := by
      funext k
      rw [← hg]
      rfl
    rw [heq]
    exact hweak g v
  have hHyp : GKModuleDensity.Hyp (restrictCompact hW) (restrictLie hW) :=
    { irreducible := isIrreducibleGKModule_restrict hWi
      admissible := isAdmissibleGKModule_restrict hW hWa
      finite := hfinW
      continuous := hcontW }
  let Y := multiplicity hW hMs
  let : AddCommGroup Y := GKTensorEvaluation.gkTensorMultiplicityGroup (V := W) (W := M)
    (restrictCompact hW) (restrictLie hW) (restrictCompact hMs) (restrictLie hMs)
  let τ : Representation ℂ G Y := multiplicityAction hW hMs hMf hσκ hσπ
  let Ξ : W ⊗[ℂ] Y →ₗ[ℂ] V := tensorEvaluation hW hMs
  have hinj : Function.Injective Ξ := tensorEvaluation_injective hW hMs hHyp
  have hle : LinearMap.range Ξ ≤ M := by
    rintro _ ⟨t, rfl⟩
    exact tensorEvaluation_mem hW hMs t
  have hK := tensorEvaluation_compact hW hMs
  have hL := tensorEvaluation_lie hW hMs
  have hG := tensorEvaluation_finite hW hMs hMf hσκ hσπ
  let : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hWi.1
  let : Nontrivial Y := nontrivial_multiplicity hW hMs hWM hWi.1
  obtain ⟨hrange, hτirr⟩ := range_eq_and_irreducible_of_tensor (X := W) (Y := Y)
    (restrictCompact hW) (restrictLie hW) τ κ π σ M Ξ hinj hle hK hL hG hirr
  have hFinite (x : W) : FiniteVectors.IsFiniteVector (restrictCompact hW) x := by
    obtain ⟨F, hxF, hF, hFs⟩ := hfinW x
    let S : Subrepresentation (restrictCompact hW) := ⟨F, fun k _ hy => hFs k _ hy⟩
    have : Module.Finite ℂ S.toSubmodule := hF
    exact FiniteVectors.isFiniteVector_of_mem _ S hxF
  have hτadm : Langlands.IsAdmissible τ := admissible_of_tensor (X := W) (Y := Y)
    (restrictCompact hW) τ κ σ M Ξ hinj hle hK hG hsm hadm hFinite hcontW
  exact ⟨W, hWi, hWM, hWa, Y, inferInstance, inferInstance, τ, Ξ, inferInstance, hinj,
    hrange, hτirr, hτadm, hK, hL, hG⟩

end Langlands.Automorphic.PlaceComponent
