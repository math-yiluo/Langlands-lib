import Langlands.Representation.NormalizedIntertwining.WeylPairingCovariance
import Langlands.Representation.NormalizedIntertwining.CocycleIntegral
import Langlands.Representation.Whittaker.GelfandGraev

/-! # The Whittaker functional on a permuted inducing tensor -/

noncomputable section

set_option maxHeartbeats 600000

namespace Langlands.Endoscopy.GenericIntertwining.BlockModels

open GeneralLinear NormalizedIntertwining Whittaker

universe u v

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {N : ℕ} {B : BlockShape N}
    {T : F.TopologicalData} (π : Blocks.{u,v} T B) (σ τ : Equiv.Perm (Fin B.length))
    (ω : Module.Dual ℂ (BlockTensor T B π))

/-- Act on a linear form by transporting its argument back to the original order. -/
def permutedDual : Module.Dual ℂ (BlockTensor T (permutedShape B σ) (permutedBlocks σ π)) :=
  ω.comp (tensorReindex π σ).symm.toLinearMap

theorem permutedDual_apply (x : BlockTensor T B π) :
    permutedDual π σ ω (tensorReindex π σ x) = ω x := by
  change ω ((tensorReindex π σ).symm (tensorReindex π σ x)) = _
  rw [LinearEquiv.symm_apply_apply]

theorem permutedDual_ne_zero (hω : ω ≠ 0) : permutedDual π σ ω ≠ 0 := by
  intro h
  apply hω
  apply LinearMap.ext
  intro x
  rw [← permutedDual_apply π σ ω x, h]
  rfl

theorem permutedDual_one : permutedDual π 1 ω = ω := by
  apply LinearMap.ext
  intro x
  have h := permutedDual_apply π 1 ω x
  have hid : tensorReindex π 1 x = x := by
    change PiTensorProduct.reindex ℂ (fun i => (π i : Type v)) (Equiv.refl _) x = x
    rw [PiTensorProduct.reindex_refl]
    rfl
  rw [hid] at h
  exact h

theorem permutedDual_mul :
    permutedDual (permutedBlocks σ π) τ (permutedDual π σ ω) = permutedDual π (τ * σ) ω := by
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := (tensorReindex π (τ * σ)).surjective x
  have hm : tensorReindex (permutedBlocks σ π) τ (tensorReindex π σ y) =
      tensorReindex π (τ * σ) y := PiTensorProduct.reindex_reindex σ τ y
  erw [permutedDual_apply π (τ * σ) ω, ← hm, permutedDual_apply, permutedDual_apply]

/-- Every unipotent element of the permuted Levi comes from a unipotent
of the original Levi. The product character is unchanged. -/
theorem exists_permuted_unipotent (ψ : AddChar F.Carrier ℂ)
    (n : leviUpperUnipotent (F := F.Carrier) (permutedShape B σ)) :
    ∃ m : leviUpperUnipotent (F := F.Carrier) B,
      permutedLeviEquiv (F := F) B σ m.val = n.val ∧
      leviWhittakerCharacter B ψ m = leviWhittakerCharacter (permutedShape B σ) ψ n := by
  let := F.canonicalTopologicalData.topology
  let := isTopologicalRing F.canonicalTopologicalData
  obtain ⟨m, hm⟩ := (permutedLeviEquiv (F := F) B σ).surjective n.val
  have hu : m ∈ leviUpperUnipotent B := by
    intro i _
    obtain ⟨j, rfl⟩ := σ.symm.surjective i
    have hn := n.property j (Set.mem_univ _)
    rw [← hm] at hn
    exact hn
  refine ⟨⟨m, hu⟩, hm, ?_⟩
  rw [leviWhittakerCharacter_apply, leviWhittakerCharacter_apply,
    ← Equiv.prod_comp σ.symm (fun i => entrywiseCharacter ψ (B.size i)
      (leviUpperUnipotentCoordinate B i ⟨m, hu⟩))]
  apply Finset.prod_congr rfl
  intro i _
  have he : leviUpperUnipotentCoordinate B (σ.symm i) ⟨m, hu⟩ =
      leviUpperUnipotentCoordinate (permutedShape B σ) i n :=
    Subtype.ext (congrFun hm i)
  exact congrArg (entrywiseCharacter ψ (B.size (σ.symm i))) he

/-- Tensor transport carries the given inducing Whittaker functional to the
permuted Levi with precisely its standard character. -/
theorem permutedDual_mem (ψ : AddChar F.Carrier ℂ) :
    letI := T.topology
    ω ∈ functionals (leviUpperUnipotent B) (leviWhittakerCharacter B ψ)
      (leviTensor T B π 0).representation →
    permutedDual π σ ω ∈ functionals (leviUpperUnipotent (permutedShape B σ))
      (leviWhittakerCharacter (permutedShape B σ) ψ)
      (leviTensor T (permutedShape B σ) (permutedBlocks σ π) 0).representation := by
  let := T.topology
  intro hω n x
  obtain ⟨m, hm, hχ⟩ := exists_permuted_unipotent (F := F) (B := B) σ ψ n
  obtain ⟨y, rfl⟩ := (tensorReindex π σ).surjective x
  have he : tensorReindex π σ ((leviTensor T B π 0).representation m.val y) =
      (leviTensor T (permutedShape B σ) (permutedBlocks σ π) 0).representation n.val
        (tensorReindex π σ y) := by
    rw [← hm]
    exact leviTensor_reindex (π := π) (s := 0) σ m.val y
  erw [← he, permutedDual_apply π σ ω, permutedDual_apply π σ ω, ← hχ]
  exact hω m y

end Langlands.Endoscopy.GenericIntertwining.BlockModels
