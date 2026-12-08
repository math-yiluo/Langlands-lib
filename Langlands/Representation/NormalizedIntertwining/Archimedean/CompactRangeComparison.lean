import Langlands.Representation.Archimedean.RealGKSubmodule
import Langlands.Representation.Archimedean.RealSwapSurjectiveProof

/-! # Comparison of ranges after changing compact pictures -/

noncomputable section

namespace Langlands.Archimedean

variable {K V W : Type*} [Group K] [TopologicalSpace K]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ K V} {σ : Representation ℂ K W}

/-- Suppose a compact subrepresentation `U` of an admissible representation contains a
submodule `L`. If compact intertwiners `A` and `B` with `A` injective and `B` bijective
carry `U` and `L` into another representation with `A(U) ≤ B(L)`, then `U ≤ L`.
The map `B⁻¹A` carries `U` into `L` and is a surjective endomorphism of `U`. -/
theorem subrepresentation_le_of_map_le (hadm : IsAdmissibleGKModule ρ)
    (hfin : ∀ v, FiniteVectors.IsFiniteVector ρ v)
    (hcont : ∀ (v : V) (ℓ : V →ₗ[ℂ] ℂ), Continuous fun k => ℓ (ρ k v))
    (U : Subrepresentation ρ) (L : Submodule ℂ V) (hLU : L ≤ U.toSubmodule)
    (A B : ρ.IntertwiningMap σ) (hA : Function.Injective A) (hB : Function.Bijective B)
    (hAB : U.toSubmodule.map A.toLinearMap ≤ L.map B.toLinearMap) : U.toSubmodule ≤ L := by
  let e := B.ofBijective hB
  let D := e.symm.toIntertwiningMap.comp A
  have hD (u : U.toSubmodule) : D u.val ∈ L := by
    obtain ⟨l, hl, heq⟩ := hAB (Submodule.mem_map_of_mem u.property)
    have he (v : V) : e v = B v := rfl
    have hDu : D u.val = l := by
      apply e.injective
      change e (e.symm (A u.val)) = e l
      rw [e.apply_symm_apply, he]
      exact heq.symm
    exact hDu ▸ hl
  let D' : U.toSubmodule →ₗ[ℂ] U.toSubmodule :=
    (D.toLinearMap.comp U.toSubmodule.subtype).codRestrict U.toSubmodule fun u => hLU (hD u)
  have hD' (k : K) (u : U.toSubmodule) :
      D' (U.toRepresentation k u) = U.toRepresentation k (D' u) :=
    Subtype.ext (Representation.IntertwiningMap.isIntertwining ρ ρ D k u.val)
  have hi : Function.Injective D' := by
    intro u v huv
    apply Subtype.ext
    apply hA
    apply e.symm.injective
    exact congrArg Subtype.val huv
  let incl : U.toRepresentation.IntertwiningMap ρ :=
    U.toSubmodule.subtype.intertwiningMap_of_isIntertwiningMap _ _ (fun _ _ => rfl)
  have hadmU : IsAdmissibleGKModule U.toRepresentation :=
    hadm.of_injective incl Subtype.val_injective
  have hfinU (u : U.toSubmodule) : FiniteVectors.IsFiniteVector U.toRepresentation u :=
    (FiniteVectors.isFiniteVector_map_iff incl Subtype.val_injective u).mp (hfin u.val)
  have hcontU (u : U.toSubmodule) (ℓ : U.toSubmodule →ₗ[ℂ] ℂ) :
      Continuous fun k => ℓ (U.toRepresentation k u) := by
    obtain ⟨ℓ', hℓ'⟩ := LinearMap.exists_extend ℓ
    rw [← hℓ']
    exact hcont u.val ℓ'
  have hs : Function.Surjective D' := RealSwapSurjective.surjective_of_injective
    hadmU hadmU hfinU hcontU D' hD' hi LinearMap.id (fun _ _ => rfl) Function.injective_id
  intro v hv
  obtain ⟨u, hu⟩ := hs ⟨v, hv⟩
  have huv : D u.val = v := congrArg Subtype.val hu
  rw [← huv]
  exact hD u

end Langlands.Archimedean
