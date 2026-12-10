import Langlands.Representation.RealReductive.MinimalPrincipalSeriesFiniteGenerationReductionStatement
import Langlands.Representation.RealReductive.AdmissibleFiniteVectorsSmoothProof
import Langlands.Representation.RealReductive.HarishChandraModuleExistsProof
import Langlands.Representation.RealReductive.TensoringFunctor

/-! # Proof of the reduction of finite generation of minimal principal series -/

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped TensorProduct

universe u v w w'

section LieGeneration

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]

/-- A surjective linear map intertwining two Lie actions carries a finite set generating the
source under its Lie action to a finite set generating the target under its Lie action. -/
theorem lieGenerated_of_surjective {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (πV : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (πW : L →ₗ⁅ℂ⁆ Module.End ℂ W) (T : V →ₗ[ℂ] W) (hT : Function.Surjective T)
    (hTπ : ∀ (Y : L) (v : V), T (πV Y v) = πW Y (T v))
    (h : ∃ S : Set V, S.Finite ∧ ∀ U : Submodule ℂ V, S ⊆ U →
      (∀ (Y : L), ∀ v ∈ U, πV Y v ∈ U) → U = ⊤) :
    ∃ S : Set W, S.Finite ∧ ∀ U : Submodule ℂ W, S ⊆ U →
      (∀ (Y : L), ∀ v ∈ U, πW Y v ∈ U) → U = ⊤ := by
  obtain ⟨S, hS, hU⟩ := h
  refine ⟨T '' S, hS.image T, fun U hSU hUπ => ?_⟩
  have hcomap : U.comap T = ⊤ :=
    hU (U.comap T) (fun s hs => hSU ⟨s, hs, rfl⟩) (fun Y v hv => by
      rw [Submodule.mem_comap] at hv ⊢
      rw [hTπ]
      exact hUπ Y _ hv)
  rw [Submodule.eq_top_iff']
  intro w
  obtain ⟨v, rfl⟩ := hT w
  have hv : v ∈ U.comap T := hcomap ▸ Submodule.mem_top
  exact hv

/-- Tensoring with a finite-dimensional module preserves generation by a finite set under the
Lie action: if `S` generates `X` under `π_X`, then the vectors `s ⊗ b`, for `s ∈ S` and `b` in a
finite spanning set of `F`, generate `X ⊗ F` under `π_X ⊗ 1 + 1 ⊗ π_F`. -/
theorem lieGenerated_tensor {X F : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup F]
    [Module ℂ F] [Module.Finite ℂ F] (πX : L →ₗ⁅ℂ⁆ Module.End ℂ X)
    (πF : L →ₗ⁅ℂ⁆ Module.End ℂ F)
    (h : ∃ S : Set X, S.Finite ∧ ∀ U : Submodule ℂ X, S ⊆ U →
      (∀ (Y : L), ∀ v ∈ U, πX Y v ∈ U) → U = ⊤) :
    ∃ S : Set (X ⊗[ℂ] F), S.Finite ∧ ∀ U : Submodule ℂ (X ⊗[ℂ] F), S ⊆ U →
      (∀ (Y : L), ∀ v ∈ U, tensorLieAction πX πF Y v ∈ U) → U = ⊤ := by
  obtain ⟨S, hS, hU⟩ := h
  obtain ⟨B, hB⟩ := (Module.Finite.fg_top : (⊤ : Submodule ℂ F).FG)
  refine ⟨Set.image2 (fun x f => x ⊗ₜ[ℂ] f) S B, hS.image2 _ B.finite_toSet,
    fun U hSU hUπ => ?_⟩
  let M : Submodule ℂ X := ⨅ e : F, U.comap ((TensorProduct.mk ℂ X F).flip e)
  have hM : ∀ y : X, y ∈ M ↔ ∀ e : F, y ⊗ₜ[ℂ] e ∈ U := by
    intro y
    simp [M, Submodule.mem_iInf]
  have hSM : S ⊆ M := by
    intro s hs
    rw [SetLike.mem_coe, hM]
    intro e
    have hle : (⊤ : Submodule ℂ F) ≤ U.comap (TensorProduct.mk ℂ X F s) := by
      rw [← hB, Submodule.span_le]
      intro b hb
      exact hSU ⟨s, hs, b, hb, rfl⟩
    exact hle Submodule.mem_top
  have hMπ : ∀ (Y : L), ∀ y ∈ M, πX Y y ∈ M := by
    intro Y y hy
    rw [hM] at hy ⊢
    intro e
    have h1 := hUπ Y _ (hy e)
    rw [tensorLieAction_tmul] at h1
    simpa using U.sub_mem h1 (hy (πF Y e))
  have hMtop : M = ⊤ := hU M hSM hMπ
  rw [eq_top_iff, ← TensorProduct.span_tmul_eq_top, Submodule.span_le]
  rintro _ ⟨y, e, rfl⟩
  exact (hM y).1 (hMtop ▸ Submodule.mem_top) e

end LieGeneration

section Cyclic

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- For an admissible representation `π`, a smooth `K`-finite vector `x` whose `G`-translates
span a dense subspace yields a finite set generating the Harish-Chandra space under the Lie
action: a basis of the span of the `K`-translates of `x`. -/
theorem lieGenerated_of_dense_orbit (R : RealReductiveGroup 𝔸 G)
    (π : FrechetRepresentation.{v, w'} G) (hAdm : IsAdmissibleLC π.action R.maximalCompact)
    (ρ : Representation ℂ R.maximalCompact (harishChandraSpace R π))
    (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π))
    (hHC : IsHarishChandraModuleOf R π ρ dπ) (x : π.Space) (hx : x ∈ harishChandraSpace R π)
    (hdense : (Submodule.span ℂ (Set.range fun g : G => π.action g x)).topologicalClosure = ⊤) :
    ∃ S : Set (harishChandraSpace R π), S.Finite ∧
      ∀ U : Submodule ℂ (harishChandraSpace R π), S ⊆ U →
        (∀ (Y : R.complexLieAlgebra), ∀ v ∈ U, dπ Y v ∈ U) → U = ⊤ := by
  let x' : harishChandraSpace R π := ⟨x, hx⟩
  let W : Submodule ℂ (harishChandraSpace R π) := Langlands.FiniteVectors.orbitSpan ρ x'
  have hGK := hHC.2.2
  have : Module.Finite ℂ W := hGK.1 x'
  obtain ⟨B, hB⟩ := (Module.Finite.iff_fg.mp inferInstance : W.FG)
  refine ⟨B, B.finite_toSet, fun U hBU hUπ => ?_⟩
  -- the smallest Lie-stable subspace containing `W`
  let 𝒮 : Set (Submodule ℂ (harishChandraSpace R π)) :=
    {U' | W ≤ U' ∧ ∀ (Y : R.complexLieAlgebra), ∀ v ∈ U', dπ Y v ∈ U'}
  let U₀ : Submodule ℂ (harishChandraSpace R π) := sInf 𝒮
  have hWU : W ≤ U := by
    rw [← hB, Submodule.span_le]
    exact hBU
  have hU₀U : U₀ ≤ U := sInf_le ⟨hWU, hUπ⟩
  have hWU₀ : W ≤ U₀ := le_sInf fun U' hU' => hU'.1
  have hU₀π : ∀ (Y : R.complexLieAlgebra), ∀ v ∈ U₀, dπ Y v ∈ U₀ := by
    intro Y v hv
    rw [Submodule.mem_sInf] at hv ⊢
    intro U' hU'
    exact hU'.2 Y v (hv U' hU')
  have hWK : ∀ (k : R.maximalCompact), ∀ w ∈ W, ρ k w ∈ W := by
    intro k w hw
    have hle : W ≤ W.comap (ρ k) := by
      change Submodule.span ℂ _ ≤ _
      rw [Submodule.span_le]
      rintro _ ⟨g, rfl⟩
      change ρ k (ρ g x') ∈ W
      rw [← Module.End.mul_apply, ← map_mul]
      exact Langlands.FiniteVectors.action_mem_orbitSpan ρ (k * g) x'
    exact hle hw
  have hU₀K : ∀ (k : R.maximalCompact), ∀ v ∈ U₀, ρ k v ∈ U₀ := by
    intro k
    have hle : U₀ ≤ U₀.comap (ρ k) := by
      refine sInf_le ⟨fun w hw => hWU₀ (hWK k w hw), fun Y v hv => ?_⟩
      rw [Submodule.mem_comap] at hv ⊢
      rw [hGK.2.2.2 k Y v]
      exact hU₀π _ _ hv
    exact fun v hv => hle hv
  obtain ⟨hGinv, hcomap⟩ :=
    ((admissibleFiniteVectorsSmooth 𝔸 G R π hAdm).2 ρ dπ hHC).2.2 U₀ hU₀K hU₀π
  set C := (U₀.map (harishChandraSpace R π).subtype).topologicalClosure with hC
  have hxC : x ∈ C := by
    apply Submodule.le_topologicalClosure
    exact ⟨x', hWU₀ (Langlands.FiniteVectors.self_mem_orbitSpan ρ x'), rfl⟩
  have hspan : Submodule.span ℂ (Set.range fun g : G => π.action g x) ≤ C := by
    rw [Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    exact hGinv g x hxC
  have hCtop : C = ⊤ := by
    rw [eq_top_iff, ← hdense]
    exact Submodule.topologicalClosure_minimal _ hspan (Submodule.isClosed_topologicalClosure _)
  have hU₀top : U₀ = ⊤ := by
    rw [← hcomap, hCtop, Submodule.comap_top]
  exact top_le_iff.mp (hU₀top ▸ hU₀U)

end Cyclic

/-- A `(𝔤_ℂ, K)`-module generated under the Lie action by a finite set is finitely generated
over the enveloping algebra `U(𝔤_ℂ)`. -/
theorem GKModule.isFinitelyGenerated_of_lieGenerated {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸]
    [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
    (X : GKModule.{u, v, w} R)
    (h : ∃ S : Set X.Space, S.Finite ∧ ∀ U : Submodule ℂ X.Space, S ⊆ U →
      (∀ (Y : R.complexLieAlgebra), ∀ v ∈ U, X.lieAction Y v ∈ U) → U = ⊤) :
    X.IsFinitelyGenerated := by
  obtain ⟨S, hS, hU⟩ := h
  let _ : Module (UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) X.Space :=
    Module.compHom X.Space (UniversalEnvelopingAlgebra.lift ℂ X.lieAction).toRingHom
  change Module.Finite (UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) X.Space
  let N : Submodule (UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) X.Space :=
    Submodule.span _ (hS.toFinset : Set X.Space)
  have hsmul : ∀ (a : UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) (v : X.Space),
      a • v = UniversalEnvelopingAlgebra.lift ℂ X.lieAction a v := fun _ _ => rfl
  let U : Submodule ℂ X.Space :=
    { carrier := N
      add_mem' := N.add_mem
      zero_mem' := N.zero_mem
      smul_mem' := fun c v hv => by
        have hc : c • v =
            (algebraMap ℂ (UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) c) • v := by
          rw [hsmul, AlgHom.commutes, Module.algebraMap_end_apply]
        rw [hc]
        exact N.smul_mem _ hv }
  have hUtop : U = ⊤ := by
    refine hU U (fun s hs => Submodule.subset_span (by simpa using hs)) fun Y v hv => ?_
    have hY : X.lieAction Y v = (UniversalEnvelopingAlgebra.ι ℂ Y) • v := by
      rw [hsmul, UniversalEnvelopingAlgebra.lift_ι_apply]
    rw [hY]
    exact N.smul_mem _ hv
  refine ⟨⟨hS.toFinset, ?_⟩⟩
  rw [Submodule.eq_top_iff']
  intro v
  have hv : v ∈ U := hUtop ▸ Submodule.mem_top
  exact hv

/-- **Finite generation of minimal principal series from its analytic inputs.** -/
theorem minimalPrincipalSeriesFiniteGeneration_of_inputs :
    MinimalPrincipalSeriesFiniteGenerationReductionStatement.{u, v, w} := by
  intro hAdm hCyc hShift 𝔸 _ _ _ _ _ G _ _ _ R hR P hP d Y
  obtain ⟨d', hd', n, ρE, πE, T, hT, hTY⟩ := hShift 𝔸 G R hR P hP d
  obtain ⟨x, hx, hdense⟩ := hCyc 𝔸 G R hR P hP d' hd'
  obtain ⟨ρ', dπ', hHC'⟩ :=
    harishChandraModuleExists.{u, v, max v w} 𝔸 G R d'.frechetRepresentation
  let Y' : d'.HarishChandraModule := ⟨ρ', dπ', hHC'⟩
  have hAdm' : IsAdmissibleLC d'.frechetRepresentation.action R.maximalCompact :=
    hAdm 𝔸 G R P d'.inducing d'.finiteDimensional d'.exponent
  have h1 := lieGenerated_of_dense_orbit R d'.frechetRepresentation hAdm' ρ' dπ' hHC' x hx hdense
  have h2 := lieGenerated_tensor (F := Fin n → ℂ) dπ' πE h1
  have h3 := lieGenerated_of_surjective _ Y.lieAction T hT (fun Z t => (hTY Y Y').2 Z t) h2
  exact GKModule.isFinitelyGenerated_of_lieGenerated Y.toGKModule h3

end Langlands.RealReductive
