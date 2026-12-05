import Langlands.Shimura.PEL.HarrisTaylorCMSmallLevelTowerAdmissible
import Langlands.Shimura.Unitary.FiniteAdelicCompactOpenLevels

/-! # Small levels fixing vectors in the ordinary similitude representation -/

noncomputable section

namespace Langlands.Shimura.AlgebraInvolution

open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.SmallLevelGaloisTower

variable {A : Type} {R V : Type*} [Ring A] [Nontrivial A] [Algebra ℚ A] [Module.Finite ℚ A]
  [CommRing R] [AddCommGroup V] [Module R V] {σ : AlgebraInvolution ℚ A}

/-- Each smooth vector is fixed by the ordinary subgroup of some small opposite level. -/
theorem exists_smallLevel_fixes_of_isSmoothVector
    (π : Representation R σ.FiniteAdelicPoints V) {v : V} (hv : Langlands.IsSmoothVector π v) :
    ∃ U : σ.SmallLevelCategory, ∀ g ∈ (inverseOpposite U.obj).subgroup, π g v = v := by
  obtain ⟨J, hJ⟩ := hv
  obtain ⟨U, hU⟩ := exists_inverseOpposite_le (σ := σ) J.toSubgroup J.isOpen
  exact ⟨U, fun g hg => (Representation.mem_invariants _ _).mp hJ ⟨g, hU hg⟩⟩

/-- A nonzero smooth representation has a nonzero vector fixed at a small level. -/
theorem exists_smallLevel_fixedVector [Nontrivial V]
    (π : Representation R σ.FiniteAdelicPoints V) (hπ : Langlands.IsSmooth π) :
    ∃ U : σ.SmallLevelCategory,
      ∃ v : V, v ≠ 0 ∧ ∀ g ∈ (inverseOpposite U.obj).subgroup, π g v = v := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨U, hU⟩ := exists_smallLevel_fixes_of_isSmoothVector π (hπ v)
  exact ⟨U, v, hv, hU⟩

end Langlands.Shimura.AlgebraInvolution
