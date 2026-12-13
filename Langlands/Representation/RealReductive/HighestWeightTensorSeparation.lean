import Batteries.Tactic.OpenPrivate
import Langlands.Representation.RealReductive.HighestWeightTensorFiltration

/-! # Separating a character from a tensor filtration -/

noncomputable section

set_option autoImplicit false

open Langlands.Archimedean Langlands.Algebra.HarishChandra
open scoped TensorProduct
open UniversalEnvelopingAlgebra

namespace Langlands.RealReductive

open private center_sub_smul_mem_highestWeightTensorSpan from
  Langlands.Representation.RealReductive.HighestWeightTensorFiltration

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L V F I : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup F] [Module ℂ F]
  {H : LieSubalgebra ℂ L} {X : H}

local notation "U" => UniversalEnvelopingAlgebra ℂ L
local notation "Z" => Subalgebra.center ℂ U

/-- Affine normalization of a central element to distinguish two characters. -/
def normalizedCentralDifference (χ ψ : Z →ₐ[ℂ] ℂ) (z : Z) : Z :=
  (χ z - ψ z)⁻¹ • (z - algebraMap ℂ Z (ψ z))

theorem exists_normalizedCentralDifference (χ ψ : Z →ₐ[ℂ] ℂ) (hne : χ ≠ ψ) :
    ∃ a : Z, χ a = 1 ∧ ψ a = 0 := by
  obtain ⟨z, hz⟩ : ∃ z, χ z ≠ ψ z := by
    by_contra! h
    exact hne (AlgHom.ext h)
  refine ⟨normalizedCentralDifference χ ψ z, ?_, ?_⟩
  · simp [normalizedCentralDifference, inv_mul_cancel₀ (sub_ne_zero.mpr hz)]
  · simp [normalizedCentralDifference]

theorem lift_center_commutes_lie (d : L →ₗ⁅ℂ⁆ Module.End ℂ V) (z : Z) (Y : L) (v : V) :
    lift ℂ d (z : U) (d Y v) = d Y (lift ℂ d (z : U) v) := by
  rw [← lift_ι_apply, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul,
    Subalgebra.mem_center_iff.mp z.property (ι ℂ Y)]

/-- For an upper set of basis weights whose shifted characters all differ
from `χ`, one central element has value one at `χ` and kills the entire
enveloping span indexed by the set. -/
theorem exists_center_killing_highestWeightTensorSpan
    (B : SortedWeightBasis H X) (hab : IsLieAbelian H)
    (dV : L →ₗ⁅ℂ⁆ Module.End ℂ V) (dF : L →ₗ⁅ℂ⁆ Module.End ℂ F)
    (m : V) (ν : H →ₗ[ℂ] ℂ) (hm : ∀ h : H, dV h m = ν h • m)
    (hkill : ∀ Y ∈ positiveRootSubmodule H X, dV Y m = 0)
    (b : Module.Basis I ℂ F) (η : I → H →ₗ[ℂ] ℂ)
    (hb : ∀ i (h : H), dF h (b i) = η i h • b i)
    (χ : Z →ₐ[ℂ] ℂ) (s : Finset I)
    (hs : ∀ i ∈ s, ∀ j, (η i X).re < (η j X).re → j ∈ s)
    (hne : ∀ i ∈ s, χ ≠ B.highestWeightCharacter hab (ν + η i)) :
    ∃ a : Z, χ a = 1 ∧ highestWeightTensorSpan dV dF m b s ≤
      (lift ℂ (tensorLieAction dV dF) (a : U)).ker := by
  classical
  let d := tensorLieAction dV dF
  let S := highestWeightTensorSpan dV dF m b
  let g (i : I) := (η i X).re
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hsne
    · exact ⟨1, map_one χ, by simp [highestWeightTensorSpan]⟩
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image s g hsne
    let r := s.erase i
    have hr (j : I) (hj : j ∈ r) (k : I) (hjk : g j < g k) : k ∈ r :=
      Finset.mem_erase.mpr ⟨fun hki => (hmin j (Finset.mem_of_mem_erase hj)).not_gt (hki ▸ hjk),
        hs j (Finset.mem_of_mem_erase hj) k hjk⟩
    have hiUpper (j : I) (hj : g i < g j) : j ∈ r :=
      Finset.mem_erase.mpr ⟨fun hji => hj.ne (congrArg g hji).symm, hs i hi j hj⟩
    obtain ⟨a, ha, hker⟩ := ih r (Finset.erase_ssubset hi) hr
      (fun j hj => hne j (Finset.mem_of_mem_erase hj))
    obtain ⟨e, he, he0⟩ := exists_normalizedCentralDifference _ _ (hne i hi)
    let T := lift ℂ d (e : U)
    have hstable (Y : L) : (S r).comap T ≤ ((S r).comap T).comap (d Y) := by
      intro v hv
      change lift ℂ d (e : U) (d Y v) ∈ S r
      rw [lift_center_commutes_lie]
      exact highestWeightTensorSpan_stable dV dF m b r Y hv
    have hstep : S s ≤ (S r).comap T := by
      apply iSup₂_le
      intro j hj
      apply cyclicLieSubmodule_le_of_stable d _ hstable
      change T (m ⊗ₜ[ℂ] b j) ∈ S r
      by_cases hji : j = i
      · subst j
        have h := center_sub_smul_mem_highestWeightTensorSpan B hab dV dF m ν hm hkill
          b η hb i r hiUpper e
        rw [he0, zero_smul, sub_zero] at h
        exact h
      · have hv : m ⊗ₜ[ℂ] b j ∈ S r :=
          Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem (Finset.mem_erase.mpr ⟨hji, hj⟩)
            (mem_cyclicLieSubmodule d _))
        exact cyclicLieSubmodule_le_of_stable d _
          (highestWeightTensorSpan_stable dV dF m b r) hv ⟨e, rfl⟩
    refine ⟨a * e, by rw [map_mul, ha, he, one_mul], ?_⟩
    intro v hv
    change lift ℂ d ((a : U) * (e : U)) v = 0
    rw [map_mul, Module.End.mul_apply]
    exact hker (hstep hv)

end Langlands.RealReductive
