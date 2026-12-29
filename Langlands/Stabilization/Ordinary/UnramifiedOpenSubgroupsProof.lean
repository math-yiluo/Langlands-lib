import Langlands.Stabilization.Ordinary.UnramifiedDiscriminantBound
import Langlands.Stabilization.Ordinary.UnramifiedInertiaComparison
import Langlands.Stabilization.Ordinary.UnramifiedOpenSubgroups
import Langlands.Stabilization.Ordinary.EllipticComparison
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.FieldTheory.Galois.Infinite

/-! # Finiteness of open normal subgroups with restricted ramification -/

open Langlands.Global Langlands.Endoscopy.Global Langlands.Galois

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

universe u

namespace Langlands.Stabilization.Ordinary

private theorem recover_open_subgroup {F : Type u} [Field F] [NumberField F]
    (U : Subgroup (Field.absoluteGaloisGroup F))
    (ho : IsOpen (U : Set (Field.absoluteGaloisGroup F))) :
    (IntermediateField.fixedField (F := F) (E := AlgebraicClosure F) U).fixingSubgroup = U :=
  InfiniteGalois.fixingSubgroup_fixedField ⟨U, Subgroup.isClosed_of_isOpen U ho⟩

/-- Finiteness of open normal subgroups of bounded index containing the images of
inertia outside a finite set, for any choice of embeddings at the finite places. -/
theorem finite_unramified_subgroups (F : Type u) [Field F] [NumberField F]
    (e : ∀ v : FinitePlace F, AlgebraicClosure F →ₐ[F] AlgebraicClosure (FiniteCompletion F v))
    (S : Set (FinitePlace F)) (hS : S.Finite) (N : ℕ) :
    {U : Subgroup (Field.absoluteGaloisGroup F) |
      IsOpen (U : Set (Field.absoluteGaloisGroup F)) ∧ U.Normal ∧ U.index ≤ N ∧
        ∀ v, v ∉ S →
          (finitePlaceInertia v).map (decompositionMonoidHom (FiniteCompletion F v) (e v)) ≤ U}.Finite := by
  classical
  obtain ⟨B, hB⟩ := exists_discr_bound_of_ramification F hS.toFinset N
  let fixed : Subgroup (Field.absoluteGaloisGroup F) → IntermediateField F (AlgebraicClosure F) :=
    fun U => IntermediateField.fixedField U
  refine Set.Finite.of_injOn (f := fun U => (fixed U).restrictScalars ℚ) ?_ ?_
    ((NumberField.finite_of_discr_bdd (AlgebraicClosure F) B).image Subtype.val)
  · rintro U ⟨ho, hn, hd, hu⟩
    let E := fixed U
    have hfix : E.fixingSubgroup = U := recover_open_subgroup U ho
    have : FiniteDimensional F E := (InfiniteGalois.isOpen_iff_finite E).mp (by rw [hfix]; exact ho)
    have : NumberField E := NumberField.of_module_finite F E
    have : IsGalois F E := (InfiniteGalois.normal_iff_isGalois E).mp (by rw [hfix]; exact hn)
    have hdeg : Module.finrank F E ≤ N := by
      rw [E.finrank_eq_fixingSubgroup_index, hfix]
      exact hd
    refine ⟨⟨E.restrictScalars ℚ, show FiniteDimensional ℚ E from inferInstance⟩, ?_, rfl⟩
    apply hB E hdeg
    intro w hw
    let v : FinitePlace F := w.under (NumberField.RingOfIntegers F)
    have hv : v ∉ S := fun h => hw (hS.mem_toFinset.mpr h)
    have : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
    refine ramificationIdx_of_inertia_le v (e v) E ?_ w.asIdeal
    rw [hfix]
    exact hu v hv
  · intro U hU U' hU' heq
    have he : fixed U = fixed U' := IntermediateField.restrictScalars_injective ℚ heq
    exact (recover_open_subgroup U hU.1).symm.trans
      ((congrArg IntermediateField.fixingSubgroup he).trans (recover_open_subgroup U' hU'.1))

/-- Finiteness for arbitrary compatible choices of the maps at the finite places. -/
theorem unramifiedOpenSubgroupsFinite : UnramifiedOpenSubgroupsFiniteStatement := by
  intro F _ _ b V N
  let S : Set (FinitePlace F) := Sum.inr ⁻¹' (V : Set (Place F))
  have hS : S.Finite := V.finite_toSet.preimage Sum.inr_injective.injOn
  refine (finite_unramified_subgroups F (fun v => (b v).fieldEmbedding) S hS N).subset ?_
  rintro U ⟨ho, hn, hd, hu⟩
  refine ⟨ho, hn, hd, ?_⟩
  rintro v hv _ ⟨σ, hσ, rfl⟩
  exact hu v hv ⟨σ, hσ, ((b v).fieldEmbedding_res σ).symm⟩

end Langlands.Stabilization.Ordinary
