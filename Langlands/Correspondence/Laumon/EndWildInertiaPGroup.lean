import Langlands.Correspondence.Laumon.CompletionWildInertia
import Langlands.Correspondence.Laumon.CompletionGaloisProof
import Langlands.Correspondence.Laumon.TameCovers
import Langlands.LocalFactor.Ramification.FiniteTameInertiaProof

/-!
# Wild inertia of the end field acts through `p`-groups

For a finite field `k` of characteristic `p`, every element of the wild inertia group
`endWildInertia k` of the end field has a `p`-power power in every open subgroup of the Galois
group: its image in every finite quotient has `p`-power order. The proof passes to the completed
end `LaurentSeries k` through `henselianCompletionGalois`, where the Library describes wild
inertia (`mem_map_localWildInertia_iff`) and identifies its images in finite quotients with
first lower ramification groups (`absoluteUpperWildInertia`), which are `p`-groups.
-/

noncomputable section

universe u

namespace Langlands.Henniart.Laumon

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

open IsLocalRing ValuativeRel
open Langlands.LocalGalois Langlands.LocalGalois.SepClosed Langlands.Ramification.Local

variable (k : Type u) [Field k] [Finite k]

local instance : NontriviallyNormedField (LaurentSeries k) := localNormedField (LaurentSeries k)
local instance : IsUltrametricDist (LaurentSeries k) := localNormedField_ultrametric _
local instance : CompleteSpace (LaurentSeries k) := localNormedField_complete _
local instance : Finite (ResidueField (baseIntegers (LaurentSeries k))) := localResidue_finite _

local notation "X" => LaurentSeries k
local notation "Ωx" => SeparableClosure (LaurentSeries k)

/-- The wild inertia of the end field is contained in the image, under the restriction
`completionRestriction k` from the completed end, of the Library's wild inertia of
`LaurentSeries k`. -/
theorem mem_map_localWildInertia_of_mem_endWildInertia {σ : Gal(endGenericClosure k/endField k)}
    (hσ : σ ∈ endWildInertia k) :
    σ ∈ (localWildInertia X Ωx).map (completionRestriction k) := by
  rw [mem_map_localWildInertia_iff k (henselianCompletionGalois k)]
  have hfix : ∀ x ∈ endTameField k, σ x = x :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ
  refine ⟨(IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun x hx => hfix x ?_,
    fun N hN ϖ hϖ => hfix ϖ ?_⟩
  · exact IntermediateField.adjoin.mono _ _ _ Set.subset_union_left hx
  · refine IntermediateField.subset_adjoin _ _ (Set.mem_union_right _ ?_)
    refine ⟨N, Nat.pos_of_ne_zero ?_, hN, hϖ⟩
    rintro rfl
    exact hN (dvd_zero _)

/-- The integers of a finite Galois level of `LaurentSeries k` have characteristic `p`, so `p`
lies in their maximal ideal. -/
theorem natCast_ringChar_mem_maximalIdeal (L : FiniteGaloisIntermediateField X Ωx) :
    ((ringChar k : ℕ) : (localTopologicalData X L).Integers) ∈
      maximalIdeal (localTopologicalData X L).Integers := by
  have := closure_charP k
  have h : ((ringChar k : ℕ) : (localTopologicalData X L).Integers) = 0 := by
    apply Subtype.ext
    apply Subtype.ext
    simp
  rw [h]
  exact zero_mem _

/-- The first lower ramification group of a finite Galois level of `LaurentSeries k` is a
`p`-group. -/
theorem isPGroup_lowerRamificationGroup_one_level (L : FiniteGaloisIntermediateField X Ωx) :
    IsPGroup (ringChar k) (lowerRamificationGroup (localTopologicalData X L) X 1) := by
  let := integerAction (localTopologicalData X L) X
  obtain ⟨b, hb⟩ := exists_lowerRamificationGroup_eq_bot (localTopologicalData X L) X
  exact Ramification.isPGroup_lowerGroup_one_of_terminates
    (natCast_ringChar_mem_maximalIdeal k L) ⟨b, hb b le_rfl⟩

/-- **Wild inertia of the end field is pro-`p`.** For every element `σ` of `endWildInertia k`
and every open subgroup `U` of the Galois group of the end field, some power `σ ^ p ^ n`, with
`p = ringChar k`, lies in `U`. -/
theorem exists_pow_mem_of_mem_endWildInertia {σ : Gal(endGenericClosure k/endField k)}
    (hσ : σ ∈ endWildInertia k) {U : Subgroup Gal(endGenericClosure k/endField k)}
    (hU : IsOpen (U : Set Gal(endGenericClosure k/endField k))) :
    ∃ n : ℕ, σ ^ (ringChar k) ^ n ∈ U := by
  obtain ⟨σ', hσ', rfl⟩ := Subgroup.mem_map.mp (mem_map_localWildInertia_of_mem_endWildInertia k hσ)
  have hV : (completionRestriction k) ⁻¹' (U : Set _) ∈ nhds (1 : Gal(Ωx/X)) := by
    refine ((henselianCompletionGalois k).continuous.isOpen_preimage _ hU).mem_nhds ?_
    simp only [Set.mem_preimage, map_one, SetLike.mem_coe]
    exact U.one_mem
  obtain ⟨L, hL⟩ := (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois _).mp hV
  have hW : localWildInertia X Ωx = ⨅ L : FiniteGaloisIntermediateField X Ωx,
      (lowerRamificationGroup (localTopologicalData X L) X 1).comap
        (absoluteFiniteRestriction X Ωx L).toMonoidHom :=
    absoluteUpperWildInertia X Ωx
  have hσL : (absoluteFiniteRestriction X Ωx L).toMonoidHom σ' ∈
      lowerRamificationGroup (localTopologicalData X L) X 1 := by
    rw [hW] at hσ'
    exact Subgroup.mem_comap.mp (Subgroup.mem_iInf.mp hσ' L)
  obtain ⟨n, hn⟩ := isPGroup_lowerRamificationGroup_one_level k L ⟨_, hσL⟩
  refine ⟨n, ?_⟩
  have hker : σ' ^ (ringChar k) ^ n ∈ L.fixingSubgroup := by
    have h1 : (absoluteFiniteRestriction X Ωx L).toMonoidHom (σ' ^ (ringChar k) ^ n) = 1 := by
      rw [map_pow]
      exact congrArg Subtype.val hn
    have h2 : σ' ^ (ringChar k) ^ n ∈ (AlgEquiv.restrictNormalHom L.toIntermediateField).ker := h1
    rwa [IntermediateField.restrictNormalHom_ker] at h2
  have := hL hker
  rwa [Set.mem_preimage, map_pow] at this

end Langlands.Henniart.Laumon
