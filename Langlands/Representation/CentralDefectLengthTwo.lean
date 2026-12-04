import Langlands.Representation.CentralDefectKernel
import Langlands.Representation.Aubert.General.JacquetMultiplicityIrreducibility
import Langlands.Representation.Filtration.RepresentationLength
import Mathlib.Order.SuccPred.ENat

/-! # Central differences and two-term normalized Jacquet modules -/

noncomputable section

namespace Langlands.ScalarSubReduction

universe uG uV uW uX uY

variable {H : Type uG} [Group H]
  {V : Type uV} {W : Type uW} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {A : Representation ℂ H V} {B : Representation ℂ H W}

/-- The nonzero kernel of a simple quotient of a representation of length at most
`2` is irreducible. -/
theorem irreducible_kernel_of_repLength_le_two (q : A.IntertwiningMap B)
    (hq : Function.Surjective q) (hB : B.IsIrreducible) (hA : repLength A ≤ 2)
    [Nontrivial q.ker.toSubmodule] : q.ker.toRepresentation.IsIrreducible := by
  have hlen := repLength_eq_add_of_exact (inclusion A q.ker) q (inclusion_injective A q.ker) hq
    (show LinearMap.range q.ker.toSubmodule.subtype = LinearMap.ker q.toLinearMap by
      rw [Submodule.range_subtype]; rfl)
  rw [repLength_eq_one_iff.mpr hB] at hlen
  have hle : repLength q.ker.toRepresentation ≤ 1 := by
    apply (ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp
    rw [← hlen, one_add_one_eq_two]
    exact hA
  have hpos : 0 < repLength q.ker.toRepresentation := repLength_pos_iff.mpr inferInstance
  exact repLength_eq_one_iff.mp (le_antisymm hle (Order.one_le_iff_pos.mpr hpos))

end Langlands.ScalarSubReduction

namespace Langlands.Aubert.General

open ScalarSubReduction

universe uG uV

variable {G : Type uG} [Group G] [TopologicalSpace G]
  [LocallyCompactSpace G] [NonarchimedeanGroup G] {P M U : Subgroup G}
  (h : IsSemidirectDecomposition P M U) (hU : IsClosed (U : Set G))
  (hδ : IsUnimodularModulus U hU) (A : SmoothRep.{0, uG, uV} ℂ M)

/-- The adjunction counit on normalized induction is surjective. -/
theorem firstAdjointness_eval_surjective (hproj : Continuous h.projection) :
    let I := (normalizedInductionFunctor h hU).obj A
    Function.Surjective (FirstAdjointness.equiv h hU hδ I A
      (Representation.IntertwiningMap.id I.representation)) := by
  intro I v
  obtain ⟨f, hf⟩ := normalizedInduction_eval_surjective h hU hproj A v
  exact ⟨Jacquet.Localization.mk I.representation U 1 f,
    (FirstAdjointness.equiv_mk h hU hδ I A
      (Representation.IntertwiningMap.id I.representation) f).trans hf⟩

include hδ in
/-- For unitary admissible normalized induction with Jacquet length at most two,
a non-scalar action of a central element whose action on the inducing datum is
scalar forces irreducibility. -/
theorem isIrreducible_of_nonscalar_jacquet_and_repLength_le_two
    (hproj : Continuous h.projection) (hcof : CompactOpenCofinal G)
    (hi : A.IsIrreducible) (ha : A.IsAdmissible)
    (z : Subgroup.center M) (c : ℂ) (hz : ∀ v : A, A.representation z v = c • v) :
    let I := (normalizedInductionFunctor h hU).obj A
    let J := (jacquetFunctor h hU).obj I
    I.IsAdmissible → IsUnitarizable I.representation → repLength J.representation ≤ 2 →
    (∃ v : J, J.representation z v ≠ c • v) → I.IsIrreducible := by
  intro I J hIa hIu hJ hnon
  let q := FirstAdjointness.equiv h hU hδ I A (Representation.IntertwiningMap.id I.representation)
  have hq : Function.Surjective q := firstAdjointness_eval_surjective h hU hδ A hproj
  obtain ⟨v, hv⟩ := hnon
  let d := centralDefectToKernel q z c hz
  have hd : d v ≠ 0 := by
    intro he
    apply hv
    apply sub_eq_zero.mp
    change (d v : J) = 0
    rw [he]
    rfl
  have : Nontrivial q.ker.toSubmodule := ⟨⟨d v, 0, hd⟩⟩
  have : Nontrivial A := IsSimpleModule.nontrivial (MonoidAlgebra ℂ M) A.representation.asModule
  exact isIrreducible_induction_of_unitary_jacquetHom_rank_le_one h hU hδ A hproj hcof hIa hIu
    (rank_intertwiningMap_le_one_of_centralDefect q hq
      (irreducible_kernel_of_repLength_le_two q hq hi hJ) ha hi z c hz ⟨v, hv⟩)

end Langlands.Aubert.General
