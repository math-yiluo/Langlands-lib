import Langlands.Representation.RealReductive.BlattnerPartitionExponents
import Langlands.Algebra.HarishChandra.CartanVermaModule

/-! # The partition character of a Verma module -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.Zuckerman

open Langlands.Algebra.HarishChandra Module

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L M : Type*} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup M] [Module ℂ M]
  {H : LieSubalgebra ℂ L} {X : H} (B : SortedWeightBasis H X)
  (hab : IsLieAbelian H) (F : M →ₗ[ℂ] (H →ₗ[ℂ] ℂ)) (α : Fin B.n → M)
  (hw : ∀ i, B.w i = F (α i))

/-- The weight of an ordered monomial in a linear parametrization of weights. -/
def monomialWeight (μ : M) (e : B.NegativeExponents) := F (μ + ∑ i, e.val i • α i)

include hw in
theorem verma_weight_apply (μ : M) (e : B.NegativeExponents) (Y : H) :
    ((highestWeightVermaAction H X (F μ)).toLieHom.comp (UniversalEnvelopingAlgebra.ι ℂ)) Y
        (B.highestWeightVermaBasis hab (F μ) e) =
      monomialWeight B F α μ e Y • B.highestWeightVermaBasis hab (F μ) e := by
  refine (B.highestWeightVermaBasis_weight hab (F μ) Y e).trans ?_
  congr 1
  simp only [monomialWeight, map_add, map_sum, map_nsmul, LinearMap.add_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, monomialRootWeight, hw, nsmul_eq_mul]

include hab hw in
/-- When negative basis letters correspond bijectively to the allowed roots, the
Verma multiplicities count partitions by those roots. -/
theorem verma_partition_formula (hF : Function.Injective F) {P : Set M}
    (hr : Set.BijOn α {i | realWeight B.w X i < 0} P) (μ χ : M) :
    let d := ((highestWeightVermaAction H X (F μ)).toLieHom.comp (UniversalEnvelopingAlgebra.ι ℂ))
    FiniteDimensional ℂ (lieHomWeightSpace d (F χ)) ∧
      finrank ℂ (lieHomWeightSpace d (F χ)) = Nat.card (Partitions P (χ - μ)) := by
  let S := {i | realWeight B.w X i < 0}
  have hfin : P.Finite := (Set.finite_range α).subset fun _ hy => by
    obtain ⟨i, _, rfl⟩ := hr.surjOn hy
    exact Set.mem_range_self i
  let p : M →+ ℝ := -(Complex.reAddGroupHom.comp
    ((LinearMap.applyₗ X).comp F).toAddMonoidHom)
  have hp (a : M) (ha : a ∈ P) : 0 < p a := by
    obtain ⟨i, hi, rfl⟩ := hr.surjOn ha
    change 0 < -(F (α i) X).re
    change (B.w i X).re < 0 at hi
    rw [hw] at hi
    exact neg_pos.mpr hi
  let f : {e // monomialWeight B F α μ e = F χ} ≃ Partitions P (χ - μ) :=
    (Equiv.subtypeEquivRight (fun e => by
      change F (μ + ∑ i, e.val i • α i) = F χ ↔ (∑ i, e.val i • α i) = χ - μ
      rw [hF.eq_iff, eq_sub_iff_add_eq, add_comm μ])).trans (exponentPartitionEquiv S α hr (χ - μ))
  have := finite_partitions p hp hfin (χ - μ)
  have := Finite.of_injective f f.injective
  obtain ⟨hfd, hdim⟩ := finite_weight_fibre
    ((highestWeightVermaAction H X (F μ)).toLieHom.comp (UniversalEnvelopingAlgebra.ι ℂ))
    (B.highestWeightVermaBasis hab (F μ)) (monomialWeight B F α μ)
    (verma_weight_apply B hab F α hw μ) (F χ)
  exact ⟨hfd, hdim.trans (Nat.card_congr f)⟩

end Langlands.RealReductive.Zuckerman
