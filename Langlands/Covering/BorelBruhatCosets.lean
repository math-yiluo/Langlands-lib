import Langlands.Covering.GenuineBorelConstantTerm
import Langlands.Group.GL.UpperBruhatFiltrationGeometryProof
import Langlands.Group.GL.UpperBruhatCoordinatesProof

/-! # Bruhat representatives of the rational Borel cosets -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Covering.GenuineAutomorphic

open Langlands.GeneralLinear Langlands.Global

universe u

variable {K : Type u} [Field K] {r : ℕ}

section Permutation

variable {R : Type u} [CommRing R]

/-- The two matrix models of the permutation taking `e_j` to `e_(w j)` agree. -/
theorem permGL_eq_permutation (w : Equiv.Perm (Fin r)) :
    GroupScheme.GeneralLinear.permGL R w = permutation r R w := by
  apply Units.ext
  ext i j
  simp [GroupScheme.GeneralLinear.coe_permGL, GroupScheme.GeneralLinear.permMatrix,
    permutation_entry, eq_comm]

end Permutation

/-- The rational representatives `P_w⁻¹ v`, with `v ∈ N ∩ P_w N⁻ P_w⁻¹`. -/
def borelBruhatRepresentative
    (x : Σ w : Equiv.Perm (Fin r), permutationUnipotentMinus r K w⁻¹) : RationalGL K r :=
  permutation r K x.1⁻¹ * x.2.val

private theorem borelBruhatRepresentative_mem
    (x : Σ w : Equiv.Perm (Fin r), permutationUnipotentMinus r K w⁻¹) :
    borelBruhatRepresentative x ∈ upperBruhatCell r K x.1⁻¹ := by
  simpa only [borelBruhatRepresentative, upperBruhatCellMap_val, OneMemClass.coe_one, one_mul] using
    (upperBruhatCellMap r K x.1⁻¹ (1, x.2)).property

/-- The Bruhat representatives give an equivalence with the cosets used in the Eisenstein sum. -/
def borelBruhatCosets :
    (Σ w : Equiv.Perm (Fin r), permutationUnipotentMinus r K w⁻¹) ≃
      RationalParabolicCosets K (BlockShape.singletons r) := by
  let B := BlockShape.singletons r
  let q := Quotient.mk (QuotientGroup.rightRel (B.parabolic K))
  refine Equiv.ofBijective (fun x => q (borelBruhatRepresentative x)) ⟨?_, ?_⟩
  · intro x y heq
    have hb : borelBruhatRepresentative x * (borelBruhatRepresentative y)⁻¹ ∈ B.parabolic K :=
      QuotientGroup.rightRel_apply.mp (Quotient.exact heq.symm)
    let b : upperTriangularSubgroup r K := ⟨_, (BlockShape.singletons_mem_parabolic_iff K _).1 hb⟩
    have hbxy : b.val * borelBruhatRepresentative y = borelBruhatRepresentative x :=
      inv_mul_cancel_right _ _
    have hx := borelBruhatRepresentative_mem x
    have hy := mul_mem_upperBruhatCell r K y.1⁻¹ b (borelBruhatRepresentative_mem y)
    rw [hbxy] at hy
    have hw : x.1 = y.1 := inv_injective (upperBruhatCell_index_eq hx hy)
    obtain ⟨w, a⟩ := x
    obtain ⟨w', a'⟩ := y
    change w = w' at hw
    subst w'
    have hcell : upperBruhatCellMap r K w⁻¹ (b, a') = upperBruhatCellMap r K w⁻¹ (1, a) := by
      apply Subtype.ext
      simpa only [upperBruhatCellMap_val, borelBruhatRepresentative, OneMemClass.coe_one,
        one_mul, mul_assoc] using hbxy
    have hcoord := UpperBruhatCoordinates.upperBruhatCellMap_injective w⁻¹ hcell
    exact congrArg (Sigma.mk w) (congrArg Prod.snd hcoord).symm
  · intro c
    obtain ⟨g, rfl⟩ := Quotient.exists_rep c
    have hex : ∃ w : Equiv.Perm (Fin r), g ∈ upperBruhatCell r K w⁻¹ := by
      obtain ⟨w, hw⟩ := exists_mem_upperBruhatCell g
      exact ⟨w⁻¹, by simpa only [inv_inv] using hw⟩
    obtain ⟨w, hw⟩ := hex
    obtain ⟨⟨b, v⟩, h⟩ := UpperBruhatCoordinates.upperBruhatCellMap_surjective w⁻¹ ⟨g, hw⟩
    have hg : b.val * borelBruhatRepresentative ⟨w, v⟩ = g := by
      simpa only [borelBruhatRepresentative, upperBruhatCellMap_val, mul_assoc] using
        congrArg Subtype.val h
    refine ⟨⟨w, v⟩, Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)⟩
    rw [← hg, mul_inv_cancel_right]
    exact (BlockShape.singletons_mem_parabolic_iff K _).2 b.2

@[simp] theorem borelBruhatCosets_apply
    (x : Σ w : Equiv.Perm (Fin r), permutationUnipotentMinus r K w⁻¹) :
    borelBruhatCosets x = Quotient.mk (QuotientGroup.rightRel _) (borelBruhatRepresentative x) := rfl

end Langlands.Covering.GenuineAutomorphic
