import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallFiniteLift
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallGraphMoment

/-! # Flat pictures of compact-finite graph lifts -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Archimedean ParabolicPair Wall

universe u v b d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P : ParabolicPair R} {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {x : P.ComplexDual}

local notation "K" => R.maximalCompact

theorem finite_flat (y : P.ComplexDual) {F : P.normalizedInductionSmooth σ x}
    (hF : F ∈ kFiniteVectors (Ind P σ x) K) :
    flatTransport σ x y F ∈ kFiniteVectors (Ind P σ y) K :=
  map_mem_kFiniteVectors_of_intertwines_subgroup (flatTransport σ x y).toLinearMap
    K (flatTransport_ind σ x y) hF

namespace PrincipalGraph

variable {A : ParabolicPair P.zeroLevi} {τ : HilbertRepresentation.{v,d} A.zeroLeviSubgroup}
  {α : A.ComplexDual} (a : PrincipalGraph P.zeroLevi σ (A.normalizedInduction τ α))
  (hu : τ.IsUnitary) (hi : τ.IsIrreducible)

local notation "S" => P.refinement A
local notation "δ" => P.refinementCoefficient A τ
local notation "ν" => P.parabolicRefinementParameter A α
local notation "U" => ParabolicPair.normalizedInductionSmooth (S) (δ) ((ν) x)

set_option maxHeartbeats 1000000

include hu hi in
private theorem exists_linear (x : P.ComplexDual) :
    ∃ f : P.normalizedInductionSmooth σ x →ₗ[ℂ]
        (S).normalizedInductionSmooth (δ) ((ν) x),
      ∀ F ∈ kFiniteVectors (Ind P σ x) K, a.Relates F (f F) := by
  let V := kFiniteVectors (Ind P σ x) K
  choose H _hH h using fun F : V => a.exists_lift hu hi F.property
  let L : V →ₗ[ℂ] (S).normalizedInductionSmooth (δ) ((ν) x) := {
    toFun := H
    map_add' := fun F J => (h (F + J)).unique (by
      intro g
      rw [map_add]
      exact a.space.add_mem (h F g) (h J g))
    map_smul' := fun r F => (h (r • F)).unique (by
      intro g
      rw [map_smul]
      exact a.space.smul_mem r (h F g)) }
  obtain ⟨f, hf⟩ := LinearMap.exists_extend L
  refine ⟨f, fun F hF => ?_⟩
  have he : f F = H ⟨F,hF⟩ := LinearMap.congr_fun hf ⟨F,hF⟩
  rw [he]
  exact h ⟨F,hF⟩

/-- A linear realization of the graph lift on compact-finite sections. -/
def picture (x : P.ComplexDual) : FiniteLift σ (δ) x ((ν) x) where
  lift := (a.exists_linear hu hi x).choose
  inj F hF J hJ e := by
    have h := (a.exists_linear hu hi x).choose_spec
    exact (h F hF).injective (e.symm ▸ h J hJ)
  finite F hF := by
    obtain ⟨H, hH, h⟩ := a.exists_lift hu hi hF
    rw [((a.exists_linear hu hi x).choose_spec F hF).unique h]
    exact hH

theorem picture_relates {F : P.normalizedInductionSmooth σ x}
    (hF : F ∈ kFiniteVectors (Ind P σ x) K) :
    a.Relates F ((a.picture hu hi x).lift F) := (a.exists_linear hu hi x).choose_spec F hF

variable {a}

theorem Relates.flat (y : P.ComplexDual) {F : P.normalizedInductionSmooth σ x} {H : U}
    (h : a.Relates F H) : a.Relates (flatTransport σ x y F)
      (flatTransport (δ) ((ν) x) ((ν) y) H) := by
  apply Relates.of_compact
  intro k
  have he : levelSection τ α y k (flatTransport (δ) ((ν) x) ((ν) y) H) =
      levelSection τ α x k H := by
    apply ext_compact
    intro m
    have hm : (m.val : G) ∈ K := (SetLike.ext_iff.mp P.zeroLevi_maximalCompact m.val).mp m.property
    exact flatTransport_compact (δ) ((ν) x) ((ν) y) H ⟨_, R.maximalCompact.mul_mem k.property hm⟩
  rw [flatTransport_compact, stagesSection_apply, he]
  exact h k

variable (a) in
theorem picture_flat (y : P.ComplexDual) {F : P.normalizedInductionSmooth σ x}
    (hF : F ∈ kFiniteVectors (Ind P σ x) K) :
    (a.picture hu hi y).lift (flatTransport σ x y F) =
      flatTransport (δ) ((ν) x) ((ν) y) ((a.picture hu hi x).lift F) :=
  (a.picture_relates hu hi (finite_flat y hF)).unique ((a.picture_relates hu hi hF).flat y)

end PrincipalGraph
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
