import Langlands.Representation.CuspidalInduction.Propagate
/-! Transport the fixed vectors, not the opposite endpoint's entire
isotypic subspace. This is the shift by the backward radical in the
first-average argument. -/
noncomputable section
namespace CuspidalInduction.AtPoint
universe uk
variable {κ : Type uk} [Field κ]
open Langlands CategoryTheory Langlands.Compact Langlands.Parahoric.Coefficients Langlands.SmoothRep
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [TotallyDisconnectedSpace G]
    {V : Type (max u uk)} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
    {K J L U Q : Subgroup G} [CompactSpace K] [CompactSpace L] [CompactSpace J]
    (hK : InvertibleProOrder κ K) (hJ : InvertibleProOrder κ J)
    (D : AtPoint K L U Q) (E : AtPoint J L U Q)
    (smooth : IsSmooth π)

theorem first_average (N : S κ L) (sn : N.IsIrreducible)
    (M₀ : Subrepresentation (π.comp K.subtype)) (simple : IsAtom M₀)
    (sub : M₀.toSubmodule ≤ D.part hK smooth N)
    {m : G} (mem : m ∈ Q) (norm : ∀ k, k ∈ K ↔ m*k*m⁻¹ ∈ K)
    (levi : ∀ l ∈ L, ∀ r, r ∈ Q ↔ l*r*l⁻¹ ∈ Q)
    (le : Q ⊓ J ≤ Q ⊓ K)
    {M : Submodule κ V} (translate : M = M₀.toSubmodule.map (π m))
    (Y : Submodule κ V) (image : E.part hJ smooth N ≤ Y)
    (A : OrbitGroup π) (pos : A.H = U ⊓ J) :
    (∃ w ∈ M, w ∈ fixedVectors π (Q ⊓ K) ∧ w ≠ 0) ∧
      ∀ w ∈ M, w ∈ fixedVectors π (Q ⊓ K) → A.avg w ∈ Y := by
  obtain ⟨w,hw,hq,ne⟩ := (D.occurrence hK smooth N sn M₀ simple sub).2
  rw [translate]
  have move := shift_normal mem norm
  constructor
  · refine ⟨π m w,⟨w,hw,rfl⟩,shift_fixed move hq,?_⟩
    intro h
    exact ne (by simpa [← Module.End.mul_apply,← map_mul] using congrArg (π m⁻¹) h)
  rintro _ ⟨v,hv,rfl⟩ fixed
  have rev (a : G) : a ∈ Q ⊓ K ↔ m⁻¹*a*(m⁻¹)⁻¹ ∈ Q ⊓ K := by
    simpa [mul_assoc] using (move (m⁻¹*a*m)).symm
  have fv : v ∈ fixedVectors π (Q ⊓ K) := by
    simpa [← Module.End.mul_apply,← map_mul] using shift_fixed rev fixed
  have rad : A = Factors.radical J hJ smooth E.D.U := OrbitGroup.same (pos.trans E.pos.symm)
  rw [rad]
  apply image
  apply Blocks.shifted_along smooth hK hJ (D.levi_units hK) D.D E.D N sn D.product E.product
    (fun _ => rfl) _ mem norm (fun l => levi l.val l.property) D.neg (sub hv)
  · rw [D.neg]; exact fv
  rw [D.neg,E.neg]; exact le

end CuspidalInduction.AtPoint
