import Langlands.KTheory.MooreSymbol.LevelNeighbourhoods
import Langlands.Representation.Plancherel.RationalRestrictionSurjectivity

/-!
# Characters prescribed on `N`-th powers

Let `K` be a nonarchimedean local field with `N ≠ 0` in `K`, and let `U` be an open subgroup of
`Kˣ` on which `z ↦ z^N` is injective. Every character `δ` of `U` with open kernel has the form
`z ↦ λ(z^N)` for a character `λ` of `Kˣ` with open kernel. This is the correcting character of
the construction in Henniart–Herb, Appendix A.1 (printed pp. 185–186), as arranged in the
Library statement `Langlands.BaseChange.CyclicInductionAuxiliaryMatchingStatement`.
-/

noncomputable section

open Topology

namespace Langlands.BaseChange.ResidueRigidity

universe u

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- **Characters prescribed on `N`-th powers.** Let `N ≠ 0` in `K` and let `U` be an open
subgroup of `Kˣ` on which `z ↦ z^N` is injective. Every character `δ` of `U` with open kernel is
`z ↦ λ(z^N)` for a character `λ` of `Kˣ` with open kernel. -/
theorem exists_powerTwist {N : ℕ} (hNK : (N : K) ≠ 0) (U : Subgroup Kˣ)
    (hU : IsOpen (U : Set Kˣ)) (hinj : ∀ z ∈ U, z ^ N = 1 → z = 1) (δ : U →* Circle)
    (hδ : IsOpen ((δ.ker : Subgroup U) : Set U)) :
    ∃ l : Kˣ →* Circle, IsOpen ((l.ker : Subgroup Kˣ) : Set Kˣ) ∧
      ∀ z : U, l ((z : Kˣ) ^ N) = δ z := by
  set P : Subgroup Kˣ := U.map (powMonoidHom N)
  set pw : U →* P := (powMonoidHom N).subgroupMap U
  have hpw : ∀ z : U, ((pw z : P) : Kˣ) = (z : Kˣ) ^ N := fun z => rfl
  have hinj' : Function.Injective pw := by
    rw [injective_iff_map_eq_one]
    intro z hz
    apply Subtype.ext
    have h1 : (z : Kˣ) ^ N = 1 := by
      rw [← hpw z, hz]
      rfl
    exact hinj z z.2 h1
  set e : U ≃* P := MulEquiv.ofBijective pw ⟨hinj', (powMonoidHom N).subgroupMap_surjective U⟩
  set l₀ : P →* Circle := δ.comp e.symm.toMonoidHom
  obtain ⟨l, hl⟩ := Plancherel.exists_circle_character_extension P.subtype
    Subtype.val_injective l₀
  have hlz : ∀ z : U, l ((z : Kˣ) ^ N) = δ z := by
    intro z
    have h1 := DFunLike.congr_fun hl (pw z)
    change l ((pw z : P) : Kˣ) = l₀ (pw z) at h1
    rw [hpw] at h1
    rw [h1]
    change δ (e.symm (e z)) = δ z
    rw [MulEquiv.symm_apply_apply]
  refine ⟨l, ?_, hlz⟩
  -- an open neighbourhood of `1` inside `ker δ`
  set W : Subgroup Kˣ := (δ.ker).map U.subtype
  have hW : IsOpen (W : Set Kˣ) := by
    change IsOpen (U.subtype '' (δ.ker : Set U))
    exact hU.isOpenMap_subtype_val _ hδ
  obtain ⟨b, -, hbW⟩ := KTheory.MooreSymbol.exists_unitLevel_subset_of_mem_nhds
    (hW.mem_nhds W.one_mem)
  obtain ⟨M, -, hM⟩ := KTheory.MooreSymbol.exists_unitLevel_subset_pow hNK b
  have hker : KTheory.MooreSymbol.unitLevel K M ≤ l.ker := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := hM x hx
    obtain ⟨w', hw', hww'⟩ := Subgroup.mem_map.1 (hbW hw)
    rw [MonoidHom.mem_ker]
    have := hlz w'
    rw [show ((w' : Kˣ)) = w from hww'] at this
    rw [this]
    exact hw'
  have hopen : IsOpen (KTheory.MooreSymbol.unitLevel K M : Set Kˣ) :=
    Subgroup.isOpen_of_mem_nhds _ (KTheory.MooreSymbol.unitLevel_mem_nhds M)
  exact Subgroup.isOpen_mono hker hopen

end Langlands.BaseChange.ResidueRigidity
