import Langlands.Endoscopy.GenericIntertwining.UnitaryBlockTorus
import Langlands.Endoscopy.GenericIntertwining.UnitaryBlockGeometryProof
import Langlands.Endoscopy.GenericIntertwining.SplitBCTorusProof

/-! # Combining triangular forms along the unitary intervals -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits CentralBlocks GLBlocks Parameter ArtinBlocks
open SplitBC (Family size Index blockPos middlePos)
open SplitBC.LeviBlocks
open EvenOrthogonal (Cuts)
open scoped Classical

namespace UnitaryBlocks

/-- Every invertible complex matrix is conjugate to an upper triangular matrix whose
diagonal entries are given by a family of complex units. -/
theorem diagonal_values {r : ℕ} (A : ComplexGL r) :
    ∃ (a : Fin r → Additive ℂˣ) (C U : ComplexGL r),
      A = C * U * C⁻¹ ∧ U.val.IsUpperTriangular ∧ ∀ j, U.val j j = ((a j).toMul : ℂ) := by
  obtain ⟨C,U,hC,hU⟩ := triangular_form A
  have hn : U.val.det ≠ 0 := (Matrix.GeneralLinearGroup.det U).ne_zero
  rw [Matrix.det_of_isUpperTriangular hU] at hn
  exact ⟨fun j => .ofMul (Units.mk0 _ (Finset.prod_ne_zero_iff.mp hn j (Finset.mem_univ _))),
    C,U,hC,hU,fun _ => rfl⟩

/-- Every complex unit is the square of a complex unit. -/
private theorem half_value (a : Additive ℂˣ) :
    ∃ u : Additive ℂˣ, (a.toMul : ℂ) = (u.toMul : ℂ) ^ 2 := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (a.toMul : ℂ) (show 0 < 2 by decide)
  have hn : z ≠ 0 := fun h => a.toMul.ne_zero (by rw [← hz,h]; norm_num)
  exact ⟨.ofMul (Units.mk0 z hn),hz.symm⟩

/-- A character of the absolute lattice with prescribed values on the middle axes,
values `a` on the initial block axes and values `-d` on their reversals. -/
theorem assign (b : Family) {n : ℕ} (c : Cuts n)
    (t₀ : Index b (n - c.last) → Additive ℂˣ)
    (a d : (k : c.ends) → Fin (c.width k) → Additive ℂˣ) :
    ∃ t : Lattice (size b n) →+ Additive ℂˣ, (∀ j, t (axis (middlePos b c j)) = t₀ j) ∧
      ∀ k j, t (axis (blockPos b c k j)) = a k j ∧ t (axis (blockPos b c k j).rev) = -d k j := by
  let v : SplitBC.LeviBlocks.Coord b c → Additive ℂˣ :=
    Sum.elim (fun s => a s.1 s.2) (Sum.elim t₀ (fun s => -d s.1 s.2))
  let t := fromAxes (fun i => v ((cellEquiv (b := b) c).symm i))
  have hv (x : SplitBC.LeviBlocks.Coord b c) : t (axis (cellPos c x)) = v x := by
    unfold t
    rw [fromAxes_axis,cellEquiv_symm_cellPos]
  exact ⟨t,fun j => hv (.inr (.inl j)),fun k j => ⟨hv (.inl ⟨k,j⟩),hv (.inr (.inr ⟨k,j⟩))⟩⟩

end UnitaryBlocks

open UnitaryBlocks in
theorem unitaryBlockTorus : UnitaryBlockTorusStatement := by
  intro b n c t₀
  constructor
  · intro A B
    choose a C U hA hU ha using fun k => diagonal_values (A k)
    choose d D V hB hV hd using fun k => diagonal_values (B k)
    obtain ⟨t,h₀,ht⟩ := assign b c t₀ a d
    refine ⟨t,h₀,fun k => ?_⟩
    have h₁ (j) : (U k).val j j = ((t (axis (blockPos b c k j))).toMul : ℂ) := by
      rw [(ht k j).1,ha]
    have h₂ (j) : (V k).val j j = ((t (-axis (blockPos b c k j).rev)).toMul : ℂ) := by
      rw [map_neg,(ht k j).2,neg_neg,hd]
    refine ⟨⟨Equiv.refl _,C k,U k,hA k,hU k,h₁⟩,⟨Equiv.refl _,D k,V k,hB k,hV k,h₂⟩,fun i => ?_⟩
    rw [block_sum,Finset.sum_sub_distrib,sub_eq_add_neg,← Finset.sum_neg_distrib,hA,hB]
    exact Coordinates.mul (.conj _ (.upper _ (fun j => axis (blockPos b c k j)) (hU k) h₁))
      (.conj _ (.upper _ (fun j => -axis (blockPos b c k j).rev) (hV k) h₂))
  · intro A
    choose a C U hA hU ha using fun k => diagonal_values (A k)
    choose u hu using fun k j => half_value (a k j)
    obtain ⟨t,h₀,ht⟩ := assign b c t₀ u u
    refine ⟨t,h₀,fun k => ?_⟩
    have hr (j) : t (axis (blockPos b c k j).rev) = -t (axis (blockPos b c k j)) := by
      rw [(ht k j).1,(ht k j).2]
    have h₁ (j) : (U k).val j j = ((t (axis (blockPos b c k j))).toMul : ℂ) ^ 2 := by
      rw [(ht k j).1,ha,hu]
    refine ⟨hr,⟨Equiv.refl _,C k,U k,hA k,hU k,h₁⟩,fun i => ?_⟩
    rw [block_sum,hA]
    refine .conj _ (.upper _ (fun j => axis (blockPos b c k j) - axis (blockPos b c k j).rev) (hU k) ?_)
    intro j
    rw [h₁,map_sub,hr,sub_neg_eq_add,pow_two]
    rfl

end Langlands.Endoscopy.GenericIntertwining
